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
