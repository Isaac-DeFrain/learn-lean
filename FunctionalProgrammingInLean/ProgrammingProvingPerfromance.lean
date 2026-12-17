/- # 8 Programming, Proving, and Performance -/

-- ## 8.1 Tail Recursion

-- tail-call elimination: replcaing the current stack frame rather than pushing a new one

-- not tail-recursive; recursive call is an argument to `+`
def NonTail.sum : List Nat → Nat
  | [] => 0
  | x :: xs => x + sum xs

-- tail-recursive
def Tail.sumHelper (acc : Nat) : List Nat → Nat
  | [] => acc
  | x :: xs => sumHelper (x + acc) xs

def Tail.sum : List Nat → Nat := sumHelper 0

-- ### 8.1.1 Tail and Non-Tail Positions

-- recursive call of `Tail.sumHelper` is in _tail position_

-- ### 8.1.2 Reversing a List

-- not tail-recursive
def NonTail.reverse : List α → List α
  | [] => []
  | x :: xs => reverse xs ++ [x]

-- tail-recursive
def Tail.reverseHelper (acc : List α) : List α → List α
  | [] => acc
  | x :: xs => reverseHelper (x :: acc) xs

def Tail.reverse : List α → List α := reverseHelper []

-- ### 8.1.3 Multiple Recursive Calls

inductive BinTree (α : Type u) where
  | leaf
  | branch : BinTree α → α → BinTree α → BinTree α

def BinTree.mirror : BinTree α → BinTree α
  | .leaf => .leaf
  | .branch l x r => .branch (mirror r) x (mirror l)

-- continuation-passing style

-- the stack turns into a chain of closures on the heap

def BinTree.mirrorK : BinTree α → (BinTree α → β) → β
  | .leaf, k => k .leaf
  | .branch l x r, k =>
    mirrorK r fun r' =>
      mirrorK l fun l' =>
        k (.branch r' x l')

def BinTree.mirrorCPS (t : BinTree α) : BinTree α := mirrorK t id

-- defunctionalization

-- acts as a stack on the heap
inductive MirrorCont (α : Type u) where
  | done
  | mirrorLeft (l : BinTree α) (x : α) (k : MirrorCont α) -- right side done, left still needs mirror
  | build (r' : BinTree α) (x : α) (k : MirrorCont α)     -- both sides done, rebuild node

-- used to show recursion terminates
-- def BinTree.size : BinTree α → Nat
--   | .leaf => 0
--   | .branch l _ r => l.size + r.size + 1

-- def MirrorCont.weight : MirrorCont α → Nat
--   | .done => 0
--   | .mirrorLeft l _ k => 4 * l.size + 3 + k.weight
--   | .build _ _ k => 1 + k.weight

-- lean compiles this to a loop; avoids allocating closures
mutual
  partial def BinTree.mirrorGo : BinTree α → MirrorCont α → BinTree α
    | .leaf, k => apply k .leaf
    | .branch l x r, k => mirrorGo r (.mirrorLeft l x k)
  -- termination_by t k => 4 * t.size + k.weight + 1
  -- decreasing_by all_goals simp [BinTree.size, MirrorCont.weight] <;> omega

  partial def BinTree.apply : MirrorCont α → BinTree α → BinTree α
    | .done, t => t
    | .mirrorLeft l x k, r' => mirrorGo l (.build r' x k)
    | .build r' x k, l' => apply k (.branch r' x l')
  -- termination_by k _ => k.weight
  -- decreasing_by all_goals simp [MirrorCont.weight] <;> omega
end

def BinTree.mirrorTail (t : BinTree α) : BinTree α := mirrorGo t .done

def deep : Nat → BinTree Nat
  | 0 => .leaf
  | n + 1 => .branch (deep n) n .leaf

#guard_msgs (drop info) in
#eval (deep 10).mirrorTail

-- ### 8.1.4 Exercises

-- Translate each of the following non-tail-recursive functions into accumulator-passing
-- tail-recursive functions:

def NonTail.length : List α → Nat
  | [] => 0
  | _ :: xs => NonTail.length xs + 1

def Tail.length : List α → Nat := helper 0
where
  helper (acc : Nat) : List α → Nat
  | [] => acc
  | _ :: xs => helper (1 + acc) xs

/-- info: 100 -/
#guard_msgs in
#eval Tail.length <| List.replicate 100 0

def NonTail.factorial : Nat → Nat
  | 0 => 1
  | n + 1 => factorial n * (n + 1)

def Tail.factorial : Nat → Nat := helper 1
where
  helper (acc : Nat) : Nat → Nat
  | 0 => acc
  | n + 1 => helper ((n + 1) * acc) n

/-- info: 120 -/
#guard_msgs in
#eval Tail.factorial 5

-- The translation of `NonTail.filter` should result in a program that takes constant stack
-- space through tail recursion, and time linear in the length of the input list. A constant
-- factor overhead is acceptable relative to the original:

def NonTail.filter (p : α → Bool) : List α → List α
  | [] => []
  | x :: xs =>
    if p x then
      x :: filter p xs
    else
      filter p xs

def Tail.filter (p : α → Bool) : List α → List α := helper []
where
  helper (acc : List α) : List α → List α
  | [] => acc.reverse
  | x :: xs =>
    if p x then
      helper (x :: acc) xs
    else
      helper acc xs

/-- info: [0, 2, 4, 6, 8] -/
#guard_msgs in
#eval Tail.filter (· % 2 == 0) (0...10).toList

-- ## 8.2 Proving Equivalence

-- ### 8.2.1 Proving `sum` Equal & 8.2.2 A Second Attempt

-- auxillary fact
theorem non_tail_sum_eq_helper_acc (xs : List Nat)
    : (acc : Nat) → acc + NonTail.sum xs = Tail.sumHelper acc xs := by
  induction xs with
  | nil => intro; rfl
  | cons y ys ih =>
    intro acc
    simp +arith [NonTail.sum, Tail.sumHelper]
    exact ih (y + acc)

theorem non_tail_sum_eq_tail_sum : NonTail.sum = Tail.sum := by
  funext xs
  simp [Tail.sum]
  rw [←Nat.zero_add (NonTail.sum xs)]
  exact non_tail_sum_eq_helper_acc xs 0

-- general pattern for proving tail-recursive equals non-tail-recursive:
-- 1. discover relationship between starting acc and final result
-- 2. write the relationship as a theorem and prove by induction
-- 3. use the theorem with the actual initial acc value

-- ### 8.2.3 Functional Induction

-- Lean supports proofs by induction on the recursive call structure of functions

-- functional induction:
-- base case for each branch of function's control not including a recursive call
-- inductive step for each branch that contains recursive call

theorem non_tail_sum_eq_helper_acc' (xs : List Nat) (acc : Nat)
    : acc + NonTail.sum xs = Tail.sumHelper acc xs := by
  fun_induction Tail.sumHelper with
  | case1 n => rfl
  | case2 n y ys ih =>
    simp +arith [NonTail.sum]
    rw [Nat.add_comm n y]
    assumption

-- using grind
theorem non_tail_sum_eq_helper_acc'' (xs : List Nat) (acc : Nat)
    : acc + NonTail.sum xs = Tail.sumHelper acc xs := by
  fun_induction Tail.sumHelper <;> grind [NonTail.sum]

-- ### 8.2.4. Exercise

-- #### 8.2.4.1. Warming Up
-- Write your own proofs for `Nat.zero_add`, `Nat.add_assoc`, and `Nat.add_comm` using the
-- `induction` tactic.

example (n : Nat) : n + 0 = n := by
  induction n <;> rfl

example (n m k : Nat) : n + m + k = n + (m + k) := by
  induction n <;> simp +arith

example (n m : Nat) : n + m = m + n := by
  induction n <;> simp +arith

-- #### 8.2.4.2 More Accumulator Proofs

-- ##### 8.2.4.2.1 Reversing Lists
-- Adapt the proof for sum into a proof for `NonTail.reverse` and `Tail.reverse`.
-- The first step is to think about the relationship between the accumulator value being
-- passed to `Tail.reverseHelper` and the non-tail-recursive reverse. Just as adding a number
-- to the accumulator in `Tail.sumHelper` is the same as adding it to the overall sum, using
-- `List.cons` to add a new entry to the accumulator in `Tail.reverseHelper` is equivalent to
-- some change to the overall result. Try three or four different accumulator values with
-- pencil and paper until the relationship becomes clear. Use this relationship to prove a
-- suitable helper theorem. Try proving this helper theorem both using induction on lists and
-- via functional induction. Then, write down the overall theorem. Because `NonTail.reverse`
-- and `Tail.reverse` are polymorphic, stating their equality requires the use of `@` to stop
-- Lean from trying to figure out which type to use for `α`. Once `α` is treated as an ordinary
-- argument, `funext` should be invoked with both `α` and `xs`:

theorem non_tail_reverse_eq_helper_acc (xs : List α)
    : (acc : List α) → NonTail.reverse xs ++ acc = Tail.reverseHelper acc xs := by
  fun_induction Tail.reverseHelper [] xs with
  | case1 _ => intro; rfl
  | case2 _ x xs ih =>
    intro acc
    simp [NonTail.reverse, Tail.reverseHelper]
    exact ih (x :: acc)

theorem non_tail_reverse_eq_tail_reverse : @NonTail.reverse = @Tail.reverse := by
  funext α xs
  simp [Tail.reverse]
  rw [←List.append_nil (NonTail.reverse xs)]
  exact non_tail_reverse_eq_helper_acc xs []

-- ##### 8.2.4.2.2 Factorial
-- Prove that `NonTail.factorial` from the exercises in the previous section is equal to your
-- tail-recursive solution by finding the relationship between the accumulator and the result
-- and proving a suitable helper theorem.

theorem non_tail_factorial_eq_helper_acc (n : Nat)
    : (acc : Nat) → NonTail.factorial n * acc = Tail.factorial.helper acc n := by
  fun_induction Tail.factorial.helper 1 n with
  | case1 _ => intro; simp [NonTail.factorial, Tail.factorial.helper]
  | case2 _ n ih =>
    intro acc;
    simp [NonTail.factorial, Tail.factorial.helper]
    rw [Nat.mul_assoc]
    exact ih ((n + 1) * acc)

theorem non_tail_eq_tail_factorial : NonTail.factorial = Tail.factorial := by
  funext n
  simp [Tail.factorial]
  rw [←Nat.mul_one (NonTail.factorial n)]
  exact non_tail_factorial_eq_helper_acc n 1

-- ## 8.3 Arrays and Termination

-- array index access needs to be proven to be safe
-- for this we use LT and LE type classes

-- ### 8.3.1 Inequality

/--
info: class LT.{u} (α : Type u) : Type u
number of parameters: 1
fields:
  LT.lt : α → α → Prop
constructor:
  LT.mk.{u} {α : Type u} (lt : α → α → Prop) : LT α
-/
#guard_msgs in
#print LT

/--
info: class LE.{u} (α : Type u) : Type u
number of parameters: 1
fields:
  LE.le : α → α → Prop
constructor:
  LE.mk.{u} {α : Type u} (le : α → α → Prop) : LE α
-/
#guard_msgs in
#print LE

instance : LE Nat where
  le := Nat.le

/--
info: protected inductive Nat.le : Nat → Nat → Prop
number of parameters: 1
constructors:
Nat.le.refl : ∀ {n : Nat}, n.le n
Nat.le.step : ∀ {n m : Nat}, n.le m → n.le m.succ
-/
#guard_msgs in
#print Nat.le

-- #### 8.3.1.1 Inductively-Defined Propositions, Predicates, and Relations

-- `Nat.le` is an inductively-defined relation

-- predicate: proposition with one argument
-- relation: proposition with several arguments

-- each constructor of an inductively-defined proposition is a way to prove it

-- inductively-defined proposition
inductive EasyToProve : Prop where
  | heresTheProof

example : EasyToProve := .heresTheProof
example : EasyToProve := by constructor

-- this is like `True`

/--
info: inductive True : Prop
number of parameters: 0
constructors:
True.intro : True
-/
#guard_msgs in
#print True

-- inductively-defined predicate
inductive IsThree : Nat → Prop where
  | isThree : IsThree 3

example : IsThree 3 := .isThree
example : IsThree 3 := by constructor

inductive isFive : Nat → Prop where
  | isFive : isFive 5

-- use dependent pattern matching to refine n to 3
example : IsThree n → isFive (n + 2) := by
  intro three
  match three with
  | .isThree => constructor

example : ¬ IsThree 4 := by
  intro h
  nomatch h

-- #### 8.3.1.2 Inequality of Natural Numbers

namespace hidden

-- n ≤ n
-- if n ≤ m then n ≤ m + 1
inductive Nat.le (n : Nat) : Nat → Prop where
  | refl : Nat.le n n
  | step : Nat.le n m → Nat.le n (m + 1)

example : 4 ≤ 7 := .step (.step (.step .refl))

def Nat.lt (n m : Nat) : Prop := Nat.le (n + 1) m

local instance : LT Nat where
  lt := Nat.lt

example : 4 < 7 := .step (.step .refl)

end hidden

-- ### 8.3.2 Proving Termination

namespace hidden

def Array.map (f : α → β) (arr : Array α) : Array β :=
  helper Array.empty 0
where
  helper (acc : Array β) (index : Nat) : Array β :=
  if _ : index < arr.size then
    helper (acc.push <| f arr[index]) (index + 1)
  else
    acc
  termination_by arr.size - index -- not explicitly needed

def Array.find (arr : Array α) (p : α → Bool) : Option (Nat × α) :=
  helper 0
where
  helper (index : Nat) :=
    if _ : index < arr.size then
      let x := arr[index]
      if p x then
        some (index, x)
      else
        helper (index + 1)
    else
      none
    termination_by arr.size - index

end hidden

-- ### 8.3.3 Exercises

-- - Implement a `ForM m (Array α)` instance on arrays using a tail-recursive accumulator-passing
--   function and a `termination_by` clause.

instance [Monad m] : ForM m (Array α) α where
  forM xs action := helper xs action (pure ()) 0
where
  helper (xs : Array α) (action : α → m PUnit) (acc : m PUnit) (i : Nat) : m PUnit :=
    if _ : i < xs.size then
      helper xs action (acc *> action xs[i]) (i + 1)
    else
      acc
  termination_by xs.size - i

/-- info: 123 -/
#guard_msgs in
#eval forM #[1, 2, 3] IO.print

-- - Reimplement `Array.map`, `Array.find`, and the `ForM` instance using `for ... in ...` loops
--   in the identity monad and compare the resulting code.

def Array.map' (f : α → β) (xs : Array α) : Array β := Id.run do
  let mut acc := Array.empty
  for x in xs do
    acc := acc.push <| f x
  return acc

def Array.find (xs : Array α) (p : α → Bool) : Option α := Id.run do
  for x in xs do
    if p x then return some x
  return none

instance [Monad m] : ForM m (Array α) α where
  forM xs action := do
    for x in xs do
      action x

-- - Reimplement array reversal using a `for ... in ...` loop in the identity monad. Compare it
--   to the tail-recursive function.

-- allocates each element
def Array.reverse' (xs : Array α) : Array α := Id.run do
  let mut acc := []
  for x in xs do
    acc := x :: acc
  return acc.toArray

#eval #[1, 2, 3, 4].reverse'

-- allocates each element
def Array.reverse'' (xs : Array α) : Array α := Id.run do
  let mut acc := #[]
  for i in 0...xs.size do
    if _ : xs.size - i - 1 < xs.size then
      acc := acc.push xs[xs.size - i - 1]
  return acc

#eval #[1, 2, 3, 4].reverse''

-- in-place swaps
def Array.reverse''' (xs : Array α) : Array α := Id.run do
  let mut acc := xs
  for i in 0...((xs.size + 1) / 2) do
    if _ : i < acc.size then
      if _ : xs.size - i - 1 < acc.size then
        acc := acc.swap i (xs.size - i - 1)
  return acc

#eval #[1, 2, 3].reverse'''
#eval #[1, 2, 3, 4].reverse'''

-- ## 8.4 More Inequalities

-- ### 8.4.1 Merge Sort

-- two phases:
-- 1. split list in half, each sorted using merge sort
-- 2. merge sorted lists together

-- to merge two sorted lists, basic cases to consider:
-- 1. one input list is empty, then result is the other list
-- 2. both lists are non-empty: compare heads, result is the smaller of the two heads followed
--    by the result of merging the remaining entries

-- not structurally recursive on either list, yet Lean can prove termination

-- merge sorted lists
def merge [Ord α] : List α → List α → List α
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    match Ord.compare x y with
    | .lt | .eq => x :: merge xs (y :: ys)
    | .gt => y :: merge (x :: xs) ys

-- structurally recursive
def split : List α → List α × List α
  | [] => ([], [])
  | x :: xs =>
    let (l, r) := split xs
    (x :: r, l)

-- not structurally recursive
partial def mergeSort' [Ord α] (xs : List α) : List α :=
  if _ : xs.length < 2 then
    xs
  else
    let (l, r) := split xs
    merge (mergeSort' l) (mergeSort' r)

-- ### 8.4.2 Splitting a List Makes it Shorter

theorem split_length_sum_length (xs : List α) :
    (split xs).fst.length + (split xs).snd.length = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih =>
    simp +arith [split, ih]

theorem split_shorter_le (xs : List α) :
    (split xs).fst.length ≤ xs.length ∧ (split xs).snd.length ≤ xs.length := by
  have := split_length_sum_length xs
  omega

theorem split_shorter (xs : List α) (_ : xs.length ≥ 2) :
    (split xs).fst.length < xs.length ∧ (split xs).snd.length < xs.length := by
  match xs with
  | _ :: _ :: xs' =>
    simp +arith [split]
    apply split_shorter_le

theorem split_shorter_fst (xs : List α) (h : xs.length ≥ 2) :
    (split xs).fst.length < xs.length :=
  split_shorter xs h |>.left

theorem split_shorter_snd (xs : List α) (h : xs.length ≥ 2) :
    (split xs).snd.length < xs.length :=
  split_shorter xs h |>.right

-- using functional induction snstead

theorem split_shorter_le' (xs : List α) :
    (split xs).fst.length ≤ xs.length ∧ (split xs).snd.length ≤ xs.length := by
  fun_induction split <;> grind

-- ### 8.4.3 Merge Sort Terminates

def mergeSort [Ord α] (xs : List α) : List α :=
  if h : xs.length < 2 then
    xs
  else
    let halves := split xs
    have : xs.length ≥ 2 := by grind
    have : halves.fst.length < xs.length := by
      apply split_shorter_fst xs
      assumption
    have : halves.snd.length < xs.length := by
      apply split_shorter_snd xs
      assumption
    merge (mergeSort halves.fst) (mergeSort halves.snd)
  termination_by xs.length

/-- info: ["a", "b", "c", "d", "e"] -/
#guard_msgs in
#eval mergeSort ["b", "a", "d", "e", "c"]

/-- info: [3, 5, 15, 22] -/
#guard_msgs in
#eval mergeSort [5, 3, 22, 15]

-- ### 8.4.4 Division as Iterated Subtraction

def div (n k : Nat) (ok : k ≠ 0) : Nat :=
  if n < k then
    0
  else
    1 + div (n - k) k ok

-- ### 8.4.5 Exercises

-- Prove the following theorems without using `grind`:

-- For all natural numbers `n`, `0 < n + 1`.

example : ∀ (n : Nat), 0 < n + 1 := by simp

-- For all natural numbers `n`, `0 ≤ n`.

example : ∀ (n : Nat), 0 ≤ n := by simp

-- For all natural numbers `n` and `k`, `(n + 1) - (k + 1) = n - k`.

example : ∀ (n k : Nat), (n + 1) - (k + 1) = n - k := by simp

-- For all natural numbers `n` and `k`, if `k < n` then `n ≠ 0`.

example : ∀ (n k : Nat), k < n → n ≠ 0 := by
  intro n k h
  exact Nat.ne_zero_of_lt h

-- For all natural numbers `n`, `n - n = 0`.

example : ∀ (n : Nat), n - n = 0 := by simp

-- For all natural numbers `n` and `k`, if `n + 1 < k` then `n < k`.

example : ∀ (n k : Nat), n + 1 < k → n < k := by
  intro n k h
  exact Nat.lt_of_succ_lt h

-- ## 8.5 Bounded Numbers

-- index and proof for array access in one value

-- `Fin n` represents values < `n`

/--
info: structure Fin (n : Nat) : Type
number of parameters: 1
fields:
  Fin.val : Nat
  Fin.isLt : ↑self < n
constructor:
  Fin.mk {n : Nat} (val : Nat) (isLt : val < n) : Fin n
-/
#guard_msgs in
#print Fin

/-- info: 5 -/
#guard_msgs in
#eval (5 : Fin 8)

/-- info: 5 -/
#guard_msgs in
#eval (13 : Fin 8)

def Array.find' (arr : Array α) (p : α → Bool) : Option (Fin arr.size × α) :=
  helper 0
where
  helper (i : Nat) : Option (Fin arr.size × α) :=
    if h : i < arr.size then
      let x := arr[i]
      if p x then
        some (⟨i, h⟩, x)
      else
        helper (i + 1)
    else
      none

-- ### 8.5.1 Exercises

-- Write a function `Fin.next? : Fin n → Option (Fin n)` that returns the next largest `Fin` when
-- it would be in bounds, or none if not. Check that:
--   (3 : Fin 8).next? == some 4
--   (7 : Fin 8).next? == none

def Fin.next? (m : Fin n) : Option (Fin n) :=
  if h : m + 1 < n then
    some ⟨m + 1, h⟩
  else
    none

/-- info: some 4 -/
#guard_msgs in
#eval (3 : Fin 8).next?

/-- info: none -/
#guard_msgs in
#eval (7 : Fin 8).next?

-- ## 8.6 Insertion Sort and Array Mutation

-- insertion sort:
-- - simple, straightforward
-- - in-place algorithm, requiring no additional space to run
-- - stable sort
-- - fast when input is almost sorted

-- Lean is reference counted

-- reference counting has the disadvantage of potentially leaking circular references
-- since uncontrolled recursion and mutable references are not allowed in Lean, this is avoided

-- Lean's runtime system can check whether a reference count is about to fall to zero, and reuse
-- an existing object instead of allocating a new one; important for large arrays

-- insertion sort implementation:
-- 1. no `partial` annotation
-- 2. if passed an array with no other references, it should modify the array in-place

-- prints a message if the value has more than one reference
-- intended to be used only during development
#check dbgTraceIfShared

-- ### 8.6.1 The Inner Loop

-- tail-recursive
def insertSorted [Ord α] (xs : Array α) : Fin xs.size → Array α
  | ⟨0, _⟩ => xs
  | ⟨i + 1, _⟩ =>
    match Ord.compare xs[i] xs[i + 1] with
    | .lt | .eq => xs
    | .gt => insertSorted (xs.swap i (i + 1)) ⟨i, by grind⟩

-- ### 8.6.2 The Outer Loop

partial def insertionSortLoop' [Ord α] (xs : Array α) (i : Nat) : Array α :=
  if h : i < xs.size then
    insertionSortLoop' (insertSorted xs ⟨i, h⟩) (i + 1)
  else
    xs

#eval insertionSortLoop' #[5, 17, 3, 8] 0

-- #### 8.6.2.1 Termination

theorem insertSorted_size_eq [Ord α] (xs : Array α) :
    (i : Fin xs.size) → (insertSorted xs i).size = xs.size := by
  intro ⟨i, h⟩
  induction i generalizing xs with
  | zero => simp [insertSorted]
  | succ i ih =>
    simp [insertSorted]
    split <;> try rfl
    simp [ih]

-- simpler proof using functional induction
theorem insertSorted_size_eq' [Ord α] (xs : Array α) (i : Fin xs.size) :
    (insertSorted xs i).size = xs.size := by
  fun_induction insertSorted <;> grind

def insertionSortLoop [Ord α] (xs : Array α) (i : Nat) : Array α :=
  if h : i < xs.size then
    have : (insertSorted xs ⟨i, h⟩).size - (i + 1) < xs.size - i := by
      grind [insertSorted_size_eq]
    insertionSortLoop (insertSorted xs ⟨i, h⟩) (i + 1)
  else
    xs

-- ### 8.6.3 The Driver Function

def insertionSort [Ord α] (xs : Array α) : Array α :=
  let _ := dbgTraceIfShared "hello" xs
  insertionSortLoop xs 0

/-- info: #[1, 3, 4, 7] -/
#guard_msgs in
#eval insertionSort #[3, 1, 7, 4]

-- ### 8.6.4 Is This Really Insertion Sort?

-- in-place sorting algorithm
-- need to verify that the inner loop isn't allocating new arrays

-- simply calling `insertionSort` on an array may not be enough to check this since Lean
-- aggressively optimizes away function calls (the resulting array may just appear as a
-- constant) in the compiled code
-- easiest way to ensure this doesn't happen is to read the array via `stdin`
-- must use extra references or they may be removed from compiled code

-- adding debug tracing
-- see [SortTracing.lean](./SortTracing.lean)

-- $ lake exe sort --shared < test/sort.txt
-- --- Sorted lines: ---
-- shared RC array to swap
-- diorite
-- feldspar
-- flint
-- gneiss
-- marble
-- obsidian
-- pumice
-- schist
-- shale

-- --- Original data: ---
-- schist
-- feldspar
-- diorite
-- pumice
-- obsidian
-- shale
-- gneiss
-- marble
-- flint

-- $ lake exe sort --unique < test/sort.txt
-- diorite
-- feldspar
-- flint
-- gneiss
-- marble
-- obsidian
-- pumice
-- schist
-- shale

-- ### 8.6.5 Other Opportunities for Mutation

-- Lean attempts to reuse constructors whose reference counts are about to fall to zero
-- e.g. `List.map` mutates a list in-place if there are no other references to it

-- optimizing hot loops involves ensuring that data being modified is not references elsewhere

-- ### 8.6.6 Exercises

-- Write a function that reverses arrays. Test that if the input array has a reference count of
-- one, then your function does not allocate a new array.

-- see [ReverseTracing.lean](./ReverseTracing.lean)

-- $ lake exe reverse --unique < test/reverse.txt
-- h
-- g
-- f
-- e
-- d
-- c
-- b
-- a

-- $ lake exe reverse --shared < test/reverse.txt
-- --- Reversed lines: ---
-- shared RC array to reverse
-- h
-- g
-- f
-- e
-- d
-- c
-- b
-- a

-- --- Original data: ---
-- a
-- b
-- c
-- d
-- e
-- f
-- g
-- h

-- Implement either merge sort or quicksort for arrays. Prove that your implementation
-- terminates, and test that it doesn't allocate more arrays than expected. This is a
-- challenging exercise!

-- see [SortTracing.lean](./SortTracing.lean)

-- $ lake exe sort merge --unique < test/sort.txt
-- shared RC array to set
-- diorite
-- feldspar
-- flint
-- gneiss
-- marble
-- obsidian
-- pumice
-- schist
-- shale

-- $ lake exe sort merge --shared < test/sort.txt
-- --- Sorted lines: ---
-- shared RC array to set
-- shared RC array to set
-- diorite
-- feldspar
-- flint
-- gneiss
-- marble
-- obsidian
-- pumice
-- schist
-- shale

-- --- Original data: ---
-- schist
-- feldspar
-- diorite
-- pumice
-- obsidian
-- shale
-- gneiss
-- marble
-- flint

-- $ lake exe sort quick --unique < test/sort.txt
-- diorite
-- feldspar
-- flint
-- gneiss
-- marble
-- obsidian
-- pumice
-- schist
-- shale

-- $ lake exe sort quick --shared < test/sort.txt
-- --- Sorted lines: ---
-- shared RC array to swap
-- diorite
-- feldspar
-- flint
-- gneiss
-- marble
-- obsidian
-- pumice
-- schist
-- shale

-- --- Original data: ---
-- schist
-- feldspar
-- diorite
-- pumice
-- obsidian
-- shale
-- gneiss
-- marble
-- flint

-- ## 8.7 Special Types

-- each constructor of a datatype corresponds to an object in memory that has a header that
-- includes a tag and a reference count; arguments are pointers some other object

-- some special types:
-- - `UInt32` is defined as `Fin (2 ^ 32)` but is replaced at run-time with an actual native
--   implementation based on machine words
-- - `Nat` at run-time uses immediate machine words for sufficiently small numbers and an
--   efficient arbitrary precision arithmetic library for large numbers
-- - many `String` operations are replaced with efficient ones that mutate the run-time
--   representation of the string when possible

-- both types and proofs of propositions are erased from compiled code

-- Type                    Logical representation                        Run-time Representation
--
-- Nat                     Unary, with one pointer from each Nat.succ    Efficient arbitrary-precision integers
--
-- Int                     A sum type with constructors for positive     Efficient arbitrary-precision integers
--                         or negative values, each containing a Nat
--
-- BitVec w                A Fin with an appropriate bound 2^w           Efficient arbitrary-precision integers
--
-- UInt8, UInt16, UInt32,  A bitvector of the correct width              Fixed-precision machine integers
-- UInt64, USize
--
-- Int8, Int16, Int32,     A wrapped unsigned integer of the same width  Fixed-precision machine integers
-- Int64, ISize
--
-- Char                    A UInt32 paired with a proof that it's a      Ordinary characters
--                         valid code point
--
-- String                  A structure that contains a ByteArray in a    UTF-8-encoded string and character count
--                         field called toByteArray, along with a proof
--                         that the array is valid UTF-8
--
-- Array α                 A structure that contains a List α in a       Packed arrays of pointers to α values
--                         field called toList
--
-- Sort u                  A type                                        Erased completely
--
-- Proofs of propositions  Whatever data is suggested by the             Erased completely
--                         proposition when considered as a type of
--                         evidence

-- ### 8.7.1 Exercise

-- The definition of `Pos` does not take advantage of Lean's compilation of `Nat` to an efficient
-- type. At run time, it is essentially a linked list. Alternatively, a subtype can be defined
-- that allows Lean's fast `Nat` type to be used internally, as described in the initial section
-- on subtypes. At run time, the proof will be erased. Because the resulting structure has only a
-- single data field, it is represented as that field, which means that this new representation
-- of `Pos` is identical to that of `Nat`.

abbrev Pos : Type := { p : Nat // p ≠ 0 }

-- After proving the theorem `∀ {n k : Nat}, n ≠ 0 → k ≠ 0 → n + k ≠ 0`, define instances of
-- `ToString`, and `Add` for this new representation of `Pos`. Then, define an instance of `Mul`,
-- proving any necessary theorems along the way.

instance : ToString Pos where
  toString p := ToString.toString p.val

instance : Add Pos where
  add
    | ⟨p, hp⟩, ⟨q, hq⟩ => ⟨p + q, by grind⟩

theorem mul_pos_is_pos : ∀ {n k : Nat}, n ≠ 0 → k ≠ 0 → n * k ≠ 0 := by
  intro n k hn hk
  match n, k with
  | _ + 1, _ + 1 => simp

instance : Mul Pos where
  mul
    | ⟨p, hp⟩, ⟨q, hq⟩ => ⟨p * q, mul_pos_is_pos hp hq⟩
