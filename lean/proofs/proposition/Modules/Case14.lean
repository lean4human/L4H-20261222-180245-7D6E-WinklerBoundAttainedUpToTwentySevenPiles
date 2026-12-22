import Target
import VectorReplay

def wb14Moves0 : List ℕ :=
  [12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 12, 11, 10, 9, 8,
    7, 6, 5, 4, 3, 2, 1, 0, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2,
    1, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 10, 9, 8, 7, 6,
    5, 4, 3, 2, 12, 11]
def wb14State0 : wpVector 14 :=
  ⟨([(13, 13), (12, 12), (2, 11), (1, 3), (0, 4), (0, 5), (1, 6), (2, 7), (3, 8), (4, 9), (5, 10),
    (7, 11), (6, 10), (8, 9)]).toArray, by decide⟩

def wb14Moves1 : List ℕ :=
  [10, 9, 8, 7, 6, 5, 4, 3, 2, 6, 7, 8, 9, 10, 11, 12, 7, 8,
    9, 10, 11, 5, 6, 7, 8, 9, 10, 11, 12, 8, 6, 5, 4, 3, 5, 6,
    7, 9, 8, 9, 10, 11, 10, 9, 6, 7, 4, 5, 6, 7, 8, 9, 10, 4,
    3, 5, 4, 5, 6, 7]
def wb14State1 : wpVector 14 :=
  ⟨([(13, 13), (12, 12), (11, 11), (10, 10), (9, 9), (7, 8), (4, 7), (6, 8), (3, 5), (4, 6), (3, 5),
    (2, 2), (1, 1), (0, 0)]).toArray, by decide⟩

def wb14Moves2 : List ℕ :=
  [8, 9, 6, 7, 8, 5]

theorem wb14Moves0_sound : wpVTrace (wpVStart 14) wb14Moves0 = some wb14State0 := by
  decide +kernel

theorem wb14Moves1_sound : wpVTrace wb14State0 wb14Moves1 = some wb14State1 := by
  decide +kernel

theorem wb14Moves2_sound : wpVTrace wb14State1 wb14Moves2 = some (wpVGoal 14) := by
  decide +kernel

theorem wb14Solvable : pileSolvable 14 (winklerBound 14) := by
  have h1 : wpVTrace wb14State0 (wb14Moves1 ++ (wb14Moves2)) = some (wpVGoal 14) :=
    wpVAppend wb14State0 wb14State1 (wpVGoal 14) wb14Moves1 (wb14Moves2) wb14Moves1_sound wb14Moves2_sound
  have h0 : wpVTrace (wpVStart 14) (wb14Moves0 ++ (wb14Moves1 ++ (wb14Moves2))) = some (wpVGoal 14) :=
    wpVAppend (wpVStart 14) wb14State0 (wpVGoal 14) wb14Moves0 (wb14Moves1 ++ (wb14Moves2)) wb14Moves0_sound h1
  have hn : (wb14Moves0 ++ (wb14Moves1 ++ (wb14Moves2))).length = winklerBound 14 := by decide +kernel
  rw [← hn]
  exact wpVSolvable (wb14Moves0 ++ (wb14Moves1 ++ (wb14Moves2))) h0
