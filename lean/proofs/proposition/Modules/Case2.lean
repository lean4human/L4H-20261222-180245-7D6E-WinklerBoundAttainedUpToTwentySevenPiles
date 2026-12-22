import Target
import VectorReplay

def wb2Moves0 : List ℕ :=
  [0, 0]

theorem wb2Moves0_sound : wpVTrace (wpVStart 2) wb2Moves0 = some (wpVGoal 2) := by
  decide +kernel

theorem wb2Solvable : pileSolvable 2 (winklerBound 2) := by
  have hn : (wb2Moves0).length = winklerBound 2 := by decide +kernel
  rw [← hn]
  exact wpVSolvable (wb2Moves0) wb2Moves0_sound
