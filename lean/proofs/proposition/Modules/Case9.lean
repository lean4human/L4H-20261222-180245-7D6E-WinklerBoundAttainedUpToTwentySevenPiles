import Target
import VectorReplay

def wb9Moves0 : List ℕ :=
  [7, 6, 5, 4, 3, 2, 1, 0, 7, 6, 5, 4, 3, 2, 1, 0, 6, 5,
    4, 3, 2, 1, 7, 6, 5, 4, 3, 2, 1, 4, 5, 6, 7, 3, 4, 5,
    6, 7, 3, 2, 5, 4, 3, 2, 4, 3, 6, 5, 4, 6, 5]

theorem wb9Moves0_sound : wpVTrace (wpVStart 9) wb9Moves0 = some (wpVGoal 9) := by
  decide +kernel

theorem wb9Solvable : pileSolvable 9 (winklerBound 9) := by
  have hn : (wb9Moves0).length = winklerBound 9 := by decide +kernel
  rw [← hn]
  exact wpVSolvable (wb9Moves0) wb9Moves0_sound
