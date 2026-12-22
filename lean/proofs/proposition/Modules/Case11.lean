import Target
import VectorReplay

def wb11Moves0 : List ℕ :=
  [9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 9, 8, 7, 6, 5, 4, 3, 2,
    1, 0, 8, 7, 6, 5, 4, 3, 2, 1, 3, 4, 5, 6, 7, 8, 9, 8,
    7, 6, 5, 4, 3, 2, 1, 6, 5, 4, 3, 2, 4, 5, 6, 7, 8, 9,
    6, 7, 8, 7, 6, 5]
def wb11State0 : wpVector 11 :=
  ⟨([(10, 10), (9, 9), (2, 8), (1, 4), (5, 6), (7, 8), (3, 7), (3, 6), (2, 4), (1, 5), (0, 0)]).toArray, by decide⟩

def wb11Moves1 : List ℕ :=
  [4, 3, 2, 4, 5, 6, 7, 8, 3, 4, 5, 6, 7, 3, 4, 6, 5]

theorem wb11Moves0_sound : wpVTrace (wpVStart 11) wb11Moves0 = some wb11State0 := by
  decide +kernel

theorem wb11Moves1_sound : wpVTrace wb11State0 wb11Moves1 = some (wpVGoal 11) := by
  decide +kernel

theorem wb11Solvable : pileSolvable 11 (winklerBound 11) := by
  have h0 : wpVTrace (wpVStart 11) (wb11Moves0 ++ (wb11Moves1)) = some (wpVGoal 11) :=
    wpVAppend (wpVStart 11) wb11State0 (wpVGoal 11) wb11Moves0 (wb11Moves1) wb11Moves0_sound wb11Moves1_sound
  have hn : (wb11Moves0 ++ (wb11Moves1)).length = winklerBound 11 := by decide +kernel
  rw [← hn]
  exact wpVSolvable (wb11Moves0 ++ (wb11Moves1)) h0
