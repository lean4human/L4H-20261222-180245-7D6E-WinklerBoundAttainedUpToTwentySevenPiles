import Target
import VectorReplay

def wb8Moves0 : List ℕ :=
  [6, 5, 4, 3, 2, 1, 0, 6, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2,
    1, 3, 4, 5, 6, 2, 3, 4, 5, 6, 4, 3, 2, 1, 2, 3, 5, 4,
    3, 2, 5, 4]

theorem wb8Moves0_sound : wpVTrace (wpVStart 8) wb8Moves0 = some (wpVGoal 8) := by
  decide +kernel

theorem wb8Solvable : pileSolvable 8 (winklerBound 8) := by
  have hn : (wb8Moves0).length = winklerBound 8 := by decide +kernel
  rw [← hn]
  exact wpVSolvable (wb8Moves0) wb8Moves0_sound
