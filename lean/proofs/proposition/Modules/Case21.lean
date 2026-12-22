import Target
import VectorReplay

def wb21Moves0 : List ℕ :=
  [19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2,
    1, 0, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4,
    3, 2, 1, 0, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5,
    4, 3, 2, 1, 19, 18]
def wb21State0 : wpVector 21 :=
  ⟨([(20, 20), (1, 19), (0, 2), (0, 3), (1, 4), (2, 5), (3, 6), (4, 7), (5, 8), (6, 9), (7, 10),
    (8, 11), (9, 12), (10, 13), (11, 14), (12, 15), (13, 16), (14, 17), (18, 19), (15, 17), (16, 18)]).toArray, by decide⟩

def wb21Moves1 : List ℕ :=
  [17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 17,
    16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 19, 18, 17,
    16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 16, 15, 14,
    13, 12, 11, 10, 9, 8]
def wb21State1 : wpVector 21 :=
  ⟨([(20, 20), (19, 19), (18, 18), (2, 3), (1, 4), (0, 5), (0, 6), (1, 7), (8, 17), (2, 9), (3, 10),
    (4, 11), (5, 12), (6, 13), (7, 14), (8, 15), (9, 16), (10, 11), (12, 14), (13, 17), (15, 16)]).toArray, by decide⟩

def wb21Moves2 : List ℕ :=
  [7, 6, 5, 4, 3, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6,
    5, 4, 3, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 19, 18, 17,
    16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 10, 11, 12, 13, 14,
    15, 16, 17, 18, 19, 11]
def wb21State2 : wpVector 21 :=
  ⟨([(20, 20), (19, 19), (18, 18), (17, 17), (16, 16), (4, 5), (3, 6), (2, 7), (1, 8), (0, 9), (10, 11),
    (12, 13), (1, 2), (3, 14), (4, 15), (5, 8), (6, 11), (7, 14), (9, 13), (10, 15), (0, 12)]).toArray, by decide⟩

def wb21Moves3 : List ℕ :=
  [12, 13, 14, 15, 16, 17, 18, 10, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18,
    19, 13, 8, 9, 10, 11, 12, 7, 8, 9, 10, 9, 8, 6, 7, 8, 9, 14,
    13, 12, 11, 10, 9, 14, 15, 16, 17, 18, 15, 14, 13, 12, 11, 10, 14, 13,
    12, 11, 15, 16, 17, 16]
def wb21State3 : wpVector 21 :=
  ⟨([(20, 20), (19, 19), (18, 18), (17, 17), (16, 16), (4, 5), (6, 13), (7, 15), (12, 14), (11, 14), (9, 15),
    (10, 13), (8, 11), (3, 8), (2, 5), (4, 6), (10, 12), (3, 7), (2, 9), (1, 1), (0, 0)]).toArray, by decide⟩

def wb21Moves4 : List ℕ :=
  [15, 14, 13, 15, 16, 17, 14, 15, 16, 6, 5, 7, 6, 8, 7, 9, 8, 7,
    6, 5, 10, 9, 8, 10, 11, 12, 13, 14, 15, 11, 10, 9, 6, 7, 8, 10,
    9, 12, 11, 10, 14, 13, 12, 11, 12, 13, 14]

theorem wb21Moves0_sound : wpVTrace (wpVStart 21) wb21Moves0 = some wb21State0 := by
  decide +kernel

theorem wb21Moves1_sound : wpVTrace wb21State0 wb21Moves1 = some wb21State1 := by
  decide +kernel

theorem wb21Moves2_sound : wpVTrace wb21State1 wb21Moves2 = some wb21State2 := by
  decide +kernel

theorem wb21Moves3_sound : wpVTrace wb21State2 wb21Moves3 = some wb21State3 := by
  decide +kernel

theorem wb21Moves4_sound : wpVTrace wb21State3 wb21Moves4 = some (wpVGoal 21) := by
  decide +kernel

theorem wb21Solvable : pileSolvable 21 (winklerBound 21) := by
  have h3 : wpVTrace wb21State2 (wb21Moves3 ++ (wb21Moves4)) = some (wpVGoal 21) :=
    wpVAppend wb21State2 wb21State3 (wpVGoal 21) wb21Moves3 (wb21Moves4) wb21Moves3_sound wb21Moves4_sound
  have h2 : wpVTrace wb21State1 (wb21Moves2 ++ (wb21Moves3 ++ (wb21Moves4))) = some (wpVGoal 21) :=
    wpVAppend wb21State1 wb21State2 (wpVGoal 21) wb21Moves2 (wb21Moves3 ++ (wb21Moves4)) wb21Moves2_sound h3
  have h1 : wpVTrace wb21State0 (wb21Moves1 ++ (wb21Moves2 ++ (wb21Moves3 ++ (wb21Moves4)))) = some (wpVGoal 21) :=
    wpVAppend wb21State0 wb21State1 (wpVGoal 21) wb21Moves1 (wb21Moves2 ++ (wb21Moves3 ++ (wb21Moves4))) wb21Moves1_sound h2
  have h0 : wpVTrace (wpVStart 21) (wb21Moves0 ++ (wb21Moves1 ++ (wb21Moves2 ++ (wb21Moves3 ++ (wb21Moves4))))) = some (wpVGoal 21) :=
    wpVAppend (wpVStart 21) wb21State0 (wpVGoal 21) wb21Moves0 (wb21Moves1 ++ (wb21Moves2 ++ (wb21Moves3 ++ (wb21Moves4)))) wb21Moves0_sound h1
  have hn : (wb21Moves0 ++ (wb21Moves1 ++ (wb21Moves2 ++ (wb21Moves3 ++ (wb21Moves4))))).length = winklerBound 21 := by decide +kernel
  rw [← hn]
  exact wpVSolvable (wb21Moves0 ++ (wb21Moves1 ++ (wb21Moves2 ++ (wb21Moves3 ++ (wb21Moves4))))) h0
