import Target
import VectorReplay

def wb10Moves0 : List ℕ :=
  [8, 7, 6, 5, 4, 3, 2, 1, 0, 8, 7, 6, 5, 4, 3, 2, 1, 0,
    8, 7, 6, 5, 4, 3, 2, 1, 8, 7, 6, 5, 4, 3, 2, 1, 6, 5,
    4, 3, 2, 5, 6, 7, 8, 4, 3, 6, 5, 4, 3, 2, 7, 6, 5, 4,
    3, 7, 6, 8, 7, 4]
def wb10State0 : wpVector 10 :=
  ⟨([(9, 9), (8, 8), (7, 7), (6, 6), (4, 5), (2, 3), (3, 4), (2, 5), (1, 1), (0, 0)]).toArray, by decide⟩

def wb10Moves1 : List ℕ :=
  [5, 6, 5, 4]

theorem wb10Moves0_sound : wpVTrace (wpVStart 10) wb10Moves0 = some wb10State0 := by
  decide +kernel

theorem wb10Moves1_sound : wpVTrace wb10State0 wb10Moves1 = some (wpVGoal 10) := by
  decide +kernel

theorem wb10Solvable : pileSolvable 10 (winklerBound 10) := by
  have h0 : wpVTrace (wpVStart 10) (wb10Moves0 ++ (wb10Moves1)) = some (wpVGoal 10) :=
    wpVAppend (wpVStart 10) wb10State0 (wpVGoal 10) wb10Moves0 (wb10Moves1) wb10Moves0_sound wb10Moves1_sound
  have hn : (wb10Moves0 ++ (wb10Moves1)).length = winklerBound 10 := by decide +kernel
  rw [← hn]
  exact wpVSolvable (wb10Moves0 ++ (wb10Moves1)) h0
