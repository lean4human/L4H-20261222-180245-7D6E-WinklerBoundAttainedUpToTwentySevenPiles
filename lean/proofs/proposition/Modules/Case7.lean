import Target
import VectorReplay

def wb7Moves0 : List ℕ :=
  [5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 4,
    3, 2, 1, 4, 3, 2, 5, 4, 3, 2, 5, 4, 3]

theorem wb7Moves0_sound : wpVTrace (wpVStart 7) wb7Moves0 = some (wpVGoal 7) := by
  decide +kernel

theorem wb7Solvable : pileSolvable 7 (winklerBound 7) := by
  have hn : (wb7Moves0).length = winklerBound 7 := by decide +kernel
  rw [← hn]
  exact wpVSolvable (wb7Moves0) wb7Moves0_sound
