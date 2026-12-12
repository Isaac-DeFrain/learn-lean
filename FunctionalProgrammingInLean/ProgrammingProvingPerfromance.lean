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
