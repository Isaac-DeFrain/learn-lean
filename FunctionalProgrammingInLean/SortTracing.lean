/- §8 Programming, Proving, and Performance -/

/-
-- insertion sort
-/

def insertSorted [Ord α] (xs : Array α) : Fin xs.size → Array α
  | ⟨0, _⟩ => xs
  | ⟨i + 1, _⟩ =>
    have : i < xs.size := by grind
    match Ord.compare xs[i] xs[i + 1] with
    | .lt | .eq => xs
    | .gt =>
      have : (dbgTraceIfShared "array to swap" xs |>.swap i (i + 1)).size = xs.size := by
        grind [dbgTraceIfShared]
      insertSorted
        (dbgTraceIfShared "array to swap" xs |>.swap i (i + 1))
        ⟨i, by grind [dbgTraceIfShared]⟩

theorem insertSorted_size_eq [Ord α] (xs : Array α) (i : Fin xs.size) :
    (insertSorted xs i).size = xs.size := by
  fun_induction insertSorted <;> grind

def insertionSortLoop [Ord α] (xs : Array α) (i : Nat) : Array α :=
  if h : i < xs.size then
    have : (insertSorted xs ⟨i, h⟩).size = xs.size := by
      grind [insertSorted_size_eq]
    insertionSortLoop (insertSorted xs ⟨i, h⟩) (i + 1)
  else
    xs

def insertionSort [Ord α] (xs : Array α) : Array α :=
  insertionSortLoop xs 0

/-
-- merge sort
-/

def mergeRange [Ord α] [Inhabited α] (src dst : Array α) (lo mid hi : Nat) : Array α := Id.run do
  let mut dst := dst
  let mut i := lo
  let mut j := mid
  for k in lo...hi do
    if i < mid && (j ≥ hi || (compare src[i]! src[j]!).isLE) then
      dst := (dbgTraceIfShared "array to set" dst).set! k src[i]!
      i := i + 1
    else
      dst := (dbgTraceIfShared "array to set" dst).set! k src[j]!
      j := j + 1
  return dst

def mergeSort [Ord α] [Inhabited α] (xs : Array α) : Array α := Id.run do
  let n := xs.size
  let mut src := xs
  let mut dst := xs
  let mut width := 1
  while width < n do
    let mut lo := 0
    while lo < n do
      let mid := min (lo + width) n
      let hi := min (lo + 2 * width) n
      dst := mergeRange src dst lo mid hi
      lo := hi
    let tmp := src
    src := dst
    dst := tmp
    width := 2 * width
  return src

/-
-- quicksort
-/

def partition [Ord α] [Inhabited α] (xs : Array α) (lo hi : Nat) (hlh : lo ≤ hi) :
    Array α × { p : Nat // lo ≤ p ∧ p ≤ hi } := Id.run do
  let mut xs := (dbgTraceIfShared "array to swap" xs).swapIfInBounds ((lo + hi) / 2) hi
  let pivot := xs[hi]!
  let mut i := lo
  for j in lo...hi do
    if (compare xs[j]! pivot).isLT then
      xs := (dbgTraceIfShared "array to swap" xs).swapIfInBounds i j
      i := i + 1
  xs := xs.swapIfInBounds i hi
  if h : lo ≤ i ∧ i ≤ hi then
    (xs, ⟨i, h⟩)
  else
    (xs, ⟨lo, Nat.le_refl lo, hlh⟩)

def quickSortRange [Ord α] [Inhabited α] (xs : Array α) (lo hi : Nat) : Array α :=
  if _ : lo < hi then
    let (xs, p) := partition xs lo hi (by grind)
    let xs := quickSortRange xs lo (p - 1)
    quickSortRange xs (p + 1) hi
  else
    xs

def quickSort [Ord α] [Inhabited α] (xs : Array α) : Array α :=
  if xs.size ≤ 1 then xs else quickSortRange xs 0 (xs.size - 1)

-- read an array from lines of standard input
def getLines : IO (Array String) := do
  let stdin ← IO.getStdin
  let mut lines := #[]
  let mut currLine ← stdin.getLine
  while !currLine.isEmpty do
    -- drop trailing newline
    lines := lines.push (currLine.dropEnd 1).copy
    currLine ← stdin.getLine
  pure lines

def validSorts : List String :=
  ["insert", "merge", "quick"]

def validSortsString : String := Id.run do
  let mut str := ""
  for i in 0...validSorts.length do
    if _ : i < validSorts.length - 1 then
      str := str ++ validSorts[i] ++ ", "
    else if _ : i < validSorts.length then
      str := str ++ validSorts[i]
  pure str

def chooseSort (sort : String) [Ord α] [Inhabited α] : Array α → Array α :=
  match sort with
  | "insert" => insertionSort
  | "merge" => mergeSort
  | "quick" => quickSort
  | _ => unreachable!

def mainUnique (sort : String) : IO Unit := do
  let lines ← getLines
  for line in chooseSort sort lines do
    IO.println line

def mainShared (sort : String) : IO Unit := do
  let lines ← getLines
  IO.println "--- Sorted lines: ---"
  for line in chooseSort sort lines do
    IO.println line

  IO.println "\n--- Original data: ---"
  for line in lines do
    IO.println line

def checkSort (args : List String) : Except String (List String) :=
  match args[0]?.map (validSorts.contains ·) with
  | some true => .ok args
  | _ => .error s!"Expected sort to be one of: {validSortsString}"

def checkArg (args : List String) : Except String (List String) :=
  match args with
  | _ :: ["--shared"] | _ :: ["--unique"] => .ok args
  | _ => .error "Expected arg to either \"--shared\" or \"--unique\""

def chooseMain : List String → IO Unit
  | sort :: ["--shared"] => mainShared sort
  | sort :: ["--unique"] => mainUnique sort
  | _ => unreachable!

def main (args : List String) : IO UInt32 := do
  match checkSort args >>= checkArg with
  | .ok args => chooseMain args *> pure 0
  | .error msg => IO.println msg *> pure 1
