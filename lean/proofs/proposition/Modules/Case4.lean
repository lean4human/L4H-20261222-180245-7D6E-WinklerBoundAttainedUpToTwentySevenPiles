import Target
import VectorReplay

def wb4Moves0 : List ℕ :=
  [2, 1, 0, 2, 1, 0, 2, 1, 2, 1]

theorem wb4Moves0_sound : wpVTrace (wpVStart 4) wb4Moves0 = some (wpVGoal 4) := by
  decide +kernel

theorem wb4Solvable : pileSolvable 4 (winklerBound 4) := by
  have hn : (wb4Moves0).length = winklerBound 4 := by decide +kernel
  rw [← hn]
  exact wpVSolvable (wb4Moves0) wb4Moves0_sound
