import Target
import VectorReplay

def wb18Moves0 : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 0,
    1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 1, 2,
    3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4,
    5, 6, 7, 8, 9, 10]
def wb18State0 : wpVector 18 :=
  ⟨([(2, 4), (3, 5), (2, 6), (3, 7), (4, 8), (5, 9), (6, 10), (7, 11), (8, 12), (9, 13), (10, 14),
    (1, 11), (12, 15), (13, 16), (14, 17), (15, 17), (1, 16), (0, 0)]).toArray, by decide⟩

def wb18Moves1 : List ℕ :=
  [11, 12, 13, 14, 15, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14,
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 10, 9, 8,
    7, 6, 5, 4, 3, 2, 1, 0, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2,
    1, 0, 9, 8, 7, 6]
def wb18State1 : wpVector 18 :=
  ⟨([(17, 17), (5, 7), (4, 8), (3, 9), (6, 10), (3, 11), (12, 16), (4, 13), (5, 14), (6, 15), (7, 8),
    (9, 11), (10, 12), (13, 16), (14, 15), (2, 2), (1, 1), (0, 0)]).toArray, by decide⟩

def wb18Moves2 : List ℕ :=
  [5, 4, 3, 2, 1, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 7,
    8, 9, 10, 11, 12, 13, 9, 10, 6, 12, 11, 5, 6, 7, 8, 9, 10, 11,
    12, 13, 8, 9, 10, 11, 12, 4, 5, 6, 7, 8, 9, 10, 11, 12, 3, 4,
    5, 4, 3, 2, 7, 6]
def wb18State2 : wpVector 18 :=
  ⟨([(17, 17), (16, 16), (8, 15), (7, 14), (9, 13), (10, 11), (12, 15), (5, 12), (6, 11), (8, 13), (6, 10),
    (7, 14), (5, 9), (4, 4), (3, 3), (2, 2), (1, 1), (0, 0)]).toArray, by decide⟩

def wb18Moves3 : List ℕ :=
  [5, 4, 3, 2, 5, 8, 7, 6, 10, 9, 8, 7, 6, 5, 4, 3, 5, 6,
    7, 4, 5, 6, 9, 8, 7, 10, 11, 10, 9, 8]

theorem wb18Moves0_sound : wpVTrace (wpVStart 18) wb18Moves0 = some wb18State0 := by
  decide +kernel

theorem wb18Moves1_sound : wpVTrace wb18State0 wb18Moves1 = some wb18State1 := by
  decide +kernel

theorem wb18Moves2_sound : wpVTrace wb18State1 wb18Moves2 = some wb18State2 := by
  decide +kernel

theorem wb18Moves3_sound : wpVTrace wb18State2 wb18Moves3 = some (wpVGoal 18) := by
  decide +kernel

theorem wb18Solvable : pileSolvable 18 (winklerBound 18) := by
  have h2 : wpVTrace wb18State1 (wb18Moves2 ++ (wb18Moves3)) = some (wpVGoal 18) :=
    wpVAppend wb18State1 wb18State2 (wpVGoal 18) wb18Moves2 (wb18Moves3) wb18Moves2_sound wb18Moves3_sound
  have h1 : wpVTrace wb18State0 (wb18Moves1 ++ (wb18Moves2 ++ (wb18Moves3))) = some (wpVGoal 18) :=
    wpVAppend wb18State0 wb18State1 (wpVGoal 18) wb18Moves1 (wb18Moves2 ++ (wb18Moves3)) wb18Moves1_sound h2
  have h0 : wpVTrace (wpVStart 18) (wb18Moves0 ++ (wb18Moves1 ++ (wb18Moves2 ++ (wb18Moves3)))) = some (wpVGoal 18) :=
    wpVAppend (wpVStart 18) wb18State0 (wpVGoal 18) wb18Moves0 (wb18Moves1 ++ (wb18Moves2 ++ (wb18Moves3))) wb18Moves0_sound h1
  have hn : (wb18Moves0 ++ (wb18Moves1 ++ (wb18Moves2 ++ (wb18Moves3)))).length = winklerBound 18 := by decide +kernel
  rw [← hn]
  exact wpVSolvable (wb18Moves0 ++ (wb18Moves1 ++ (wb18Moves2 ++ (wb18Moves3)))) h0
