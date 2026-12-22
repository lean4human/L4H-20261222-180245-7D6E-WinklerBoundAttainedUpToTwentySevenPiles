import Target
import VectorReplay

def wb16Moves0 : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 0, 1, 2,
    3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 0, 1, 2, 3, 4, 5,
    6, 7, 8, 9, 10, 11, 12, 13, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
    10, 11, 12, 13, 10, 9]
def wb16State0 : wpVector 16 :=
  ⟨([(3, 4), (2, 5), (2, 6), (3, 7), (4, 8), (5, 9), (6, 10), (7, 11), (8, 12), (13, 15), (9, 14),
    (10, 11), (12, 15), (13, 14), (1, 1), (0, 0)]).toArray, by decide⟩

def wb16Moves1 : List ℕ :=
  [8, 7, 6, 5, 4, 3, 2, 1, 0, 11, 10, 9, 8, 7, 6, 5, 4, 3,
    2, 1, 0, 9, 8, 7, 6, 5, 4, 3, 2, 1, 5, 6, 7, 8, 9, 10,
    11, 12, 4, 5, 6, 7, 8, 9, 10, 11, 12, 6, 7, 8, 9, 10, 11, 5,
    4, 3, 2, 9, 8, 7]
def wb16State1 : wpVector 16 :=
  ⟨([(15, 15), (5, 14), (6, 13), (4, 7), (3, 10), (8, 11), (9, 12), (8, 14), (4, 11), (5, 12), (6, 7),
    (9, 13), (3, 10), (2, 2), (1, 1), (0, 0)]).toArray, by decide⟩

def wb16Moves2 : List ℕ :=
  [8, 4, 5, 6, 7, 5, 4, 3, 2, 1, 10, 9, 8, 7, 6, 4, 5, 6,
    7, 3, 4, 5, 6, 3, 4, 5, 2, 3, 4, 9, 10, 11, 10, 9, 8, 7,
    6, 5, 9, 8, 7, 6, 7, 8, 10, 9]

theorem wb16Moves0_sound : wpVTrace (wpVStart 16) wb16Moves0 = some wb16State0 := by
  decide +kernel

theorem wb16Moves1_sound : wpVTrace wb16State0 wb16Moves1 = some wb16State1 := by
  decide +kernel

theorem wb16Moves2_sound : wpVTrace wb16State1 wb16Moves2 = some (wpVGoal 16) := by
  decide +kernel

theorem wb16Solvable : pileSolvable 16 (winklerBound 16) := by
  have h1 : wpVTrace wb16State0 (wb16Moves1 ++ (wb16Moves2)) = some (wpVGoal 16) :=
    wpVAppend wb16State0 wb16State1 (wpVGoal 16) wb16Moves1 (wb16Moves2) wb16Moves1_sound wb16Moves2_sound
  have h0 : wpVTrace (wpVStart 16) (wb16Moves0 ++ (wb16Moves1 ++ (wb16Moves2))) = some (wpVGoal 16) :=
    wpVAppend (wpVStart 16) wb16State0 (wpVGoal 16) wb16Moves0 (wb16Moves1 ++ (wb16Moves2)) wb16Moves0_sound h1
  have hn : (wb16Moves0 ++ (wb16Moves1 ++ (wb16Moves2))).length = winklerBound 16 := by decide +kernel
  rw [← hn]
  exact wpVSolvable (wb16Moves0 ++ (wb16Moves1 ++ (wb16Moves2))) h0
