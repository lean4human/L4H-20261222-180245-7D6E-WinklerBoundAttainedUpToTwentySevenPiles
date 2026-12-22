import Target
import VectorReplay

def wb13Moves0 : List ℕ :=
  [11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 11, 10, 9, 8, 7, 6,
    5, 4, 3, 2, 1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 1,
    2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 8, 7, 6, 5, 4, 3, 2, 1,
    4, 5, 6, 7, 8, 9]
def wb13State0 : wpVector 13 :=
  ⟨([(12, 12), (3, 11), (2, 4), (1, 5), (6, 7), (2, 8), (3, 9), (4, 10), (5, 7), (6, 11), (1, 8),
    (9, 10), (0, 0)]).toArray, by decide⟩

def wb13Moves1 : List ℕ :=
  [10, 5, 6, 7, 8, 9, 3, 4, 5, 6, 7, 8, 9, 10, 2, 3, 4, 6,
    5, 4, 3, 2, 1, 7, 6, 5, 7, 8, 9, 3, 2, 4, 3, 2, 8, 7,
    4, 5, 6, 7, 8, 5, 4, 3, 6, 5, 4, 7, 6]

theorem wb13Moves0_sound : wpVTrace (wpVStart 13) wb13Moves0 = some wb13State0 := by
  decide +kernel

theorem wb13Moves1_sound : wpVTrace wb13State0 wb13Moves1 = some (wpVGoal 13) := by
  decide +kernel

theorem wb13Solvable : pileSolvable 13 (winklerBound 13) := by
  have h0 : wpVTrace (wpVStart 13) (wb13Moves0 ++ (wb13Moves1)) = some (wpVGoal 13) :=
    wpVAppend (wpVStart 13) wb13State0 (wpVGoal 13) wb13Moves0 (wb13Moves1) wb13Moves0_sound wb13Moves1_sound
  have hn : (wb13Moves0 ++ (wb13Moves1)).length = winklerBound 13 := by decide +kernel
  rw [← hn]
  exact wpVSolvable (wb13Moves0 ++ (wb13Moves1)) h0
