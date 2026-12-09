-- # Interlude: Tactics, Induction, and Proofs

import FunctionalProgrammingInLean.Monads
import FunctionalProgrammingInLean.ProgrammingWithDependentTypes

-- ## The Induction tactic

-- ## Tactic Golf

theorem plusR_zero_left' (k : Nat) : k = Nat.plusR 0 k := by
  induction k <;> simp [Nat.plusR] <;> assumption

-- ## Induction on Other Datatypes

def BinTree.count : BinTree α → Nat
  | .leaf => 0
  | .branch l _ r => l.count + r.count

def BinTree.mirror : BinTree α → BinTree α
  | .leaf => .leaf
  | .branch l x r => .branch r.mirror x l.mirror

theorem BinTree.mirror_count (t : BinTree α) : t.mirror.count = t.count := by
  induction t <;> simp +arith [BinTree.mirror, BinTree.count, *]

-- ## The `grind` Tactic

theorem BinTree.mirror_count' (t : BinTree α) : t.mirror.count = t.count := by
  induction t <;> grind [BinTree.mirror, BinTree.count]

-- ## Exercises

-- - Prove `plusR_succ_left` using the `induction ...with` tactic.

theorem plusR_succ_left' : (n + 1).plusR k = n.plusR k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Nat.plusR, ih]

-- - Rewrite the proof of `plusR_succ_left` to use `<;>` in a single line.

theorem plusR_succ_left'' : (n + 1).plusR k = n.plusR k + 1 := by
  induction k <;> simp [Nat.plusR, *]

-- - Prove that appending lists is associative using induction on lists:

theorem List.append_assoc' (xs ys zs : List α) : xs ++ (ys ++ zs) = (xs ++ ys) ++ zs := by
  induction xs <;> grind
