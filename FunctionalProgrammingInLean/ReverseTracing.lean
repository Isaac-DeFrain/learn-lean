/- §8 Programming, Proving, and Performance -/

-- reversing an array in-place

def reverse (xs : Array α) : Array α := Id.run do
  let mut acc := xs
  for i in 0...(acc.size / 2) do
    if _ : i < acc.size then
      if _ : acc.size - i - 1 < acc.size then
        acc := (dbgTraceIfShared "array to reverse" acc).swap i (acc.size - i - 1)
  return acc

def getLines : IO (Array String) := do
  let stdin ← IO.getStdin
  let mut lines : Array String := #[]
  let mut currLine ← stdin.getLine
  while !currLine.isEmpty do
     -- Drop trailing newline:
    lines := lines.push (currLine.dropEnd 1).copy
    currLine ← stdin.getLine
  pure lines

def mainUnique : IO Unit := do
  let lines ← getLines
  for line in reverse lines do
    IO.println line

def mainShared : IO Unit := do
  let lines ← getLines
  IO.println "--- Reversed lines: ---"
  for line in reverse lines do
    IO.println line

  IO.println ""
  IO.println "--- Original data: ---"
  for line in lines do
    IO.println line

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--shared"] => mainShared; pure 0
  | ["--unique"] => mainUnique; pure 0
  | _ =>
    IO.println "Expected either \"--shared\" or \"--unique\""
    pure 1
