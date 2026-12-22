import Target
import VectorReplay

def wb3Moves0 : List ℕ :=
  [1, 0, 1, 0, 1]

theorem wb3Moves0_sound : wpVTrace (wpVStart 3) wb3Moves0 = some (wpVGoal 3) := by
  decide +kernel

theorem wb3Solvable : pileSolvable 3 (winklerBound 3) := by
  have hn : (wb3Moves0).length = winklerBound 3 := by decide +kernel
  rw [← hn]
  exact wpVSolvable (wb3Moves0) wb3Moves0_sound
