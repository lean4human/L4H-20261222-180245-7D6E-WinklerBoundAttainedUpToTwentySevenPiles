import Target
import VectorReplay

def wb5Moves0 : List ℕ :=
  [3, 2, 1, 0, 3, 2, 1, 0, 2, 1, 3, 2, 1, 3, 2]

theorem wb5Moves0_sound : wpVTrace (wpVStart 5) wb5Moves0 = some (wpVGoal 5) := by
  decide +kernel

theorem wb5Solvable : pileSolvable 5 (winklerBound 5) := by
  have hn : (wb5Moves0).length = winklerBound 5 := by decide +kernel
  rw [← hn]
  exact wpVSolvable (wb5Moves0) wb5Moves0_sound
