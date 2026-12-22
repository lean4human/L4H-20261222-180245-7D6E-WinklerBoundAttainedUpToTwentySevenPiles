import Target
import VectorReplay

def wb20Moves0 : List ℕ :=
  [18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1,
    0, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2,
    1, 0, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2,
    1, 18, 17, 16, 15, 14]
def wb20State0 : wpVector 20 :=
  ⟨([(19, 19), (1, 18), (0, 2), (0, 3), (1, 4), (2, 5), (3, 6), (4, 7), (5, 8), (6, 9), (7, 10),
    (8, 11), (9, 12), (10, 13), (14, 18), (11, 15), (12, 16), (13, 17), (14, 16), (15, 17)]).toArray, by decide⟩

def wb20Moves1 : List ℕ :=
  [13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 16, 15, 14, 13, 12,
    11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 18, 17, 16, 15, 14, 13, 12, 11,
    10, 9, 8, 7, 6, 5, 4, 3, 2, 15, 14, 13, 12, 11, 10, 9, 8, 7,
    6, 5, 4, 3, 17, 16]
def wb20State1 : wpVector 20 :=
  ⟨([(19, 19), (18, 18), (17, 17), (3, 16), (2, 4), (1, 5), (0, 6), (0, 7), (1, 8), (2, 9), (3, 10),
    (4, 11), (5, 12), (6, 13), (7, 14), (8, 15), (10, 16), (9, 13), (11, 12), (14, 15)]).toArray, by decide⟩

def wb20Moves2 : List ℕ :=
  [15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 14, 13, 12, 11, 10,
    9, 8, 7, 6, 5, 4, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 8, 9,
    10, 11, 12, 13, 14, 15, 16, 17, 18, 16, 15, 14, 13, 12, 11, 10, 9, 8,
    7, 6, 5, 4, 13, 11]
def wb20State2 : wpVector 20 :=
  ⟨([(19, 19), (18, 18), (17, 17), (16, 16), (15, 15), (4, 5), (3, 6), (2, 7), (1, 10), (8, 11), (9, 12),
    (13, 14), (1, 2), (7, 10), (3, 4), (5, 13), (6, 12), (8, 9), (11, 14), (0, 0)]).toArray, by decide⟩

def wb20Moves3 : List ℕ :=
  [12, 14, 13, 12, 17, 16, 15, 14, 13, 15, 16, 17, 9, 10, 8, 9, 10, 11,
    12, 7, 8, 9, 10, 11, 7, 6, 5, 8, 7, 6, 14, 13, 12, 8, 9, 10,
    11, 9, 8, 7, 6, 5, 14, 15, 16, 17, 15, 14, 13, 12, 8, 7, 6, 10,
    9, 8, 7, 11, 10, 9]
def wb20State3 : wpVector 20 :=
  ⟨([(19, 19), (18, 18), (17, 17), (16, 16), (15, 15), (14, 14), (13, 13), (12, 12), (5, 11), (10, 11), (6, 9),
    (4, 8), (7, 10), (3, 7), (2, 5), (4, 9), (2, 3), (6, 8), (1, 1), (0, 0)]).toArray, by decide⟩

def wb20Moves4 : List ℕ :=
  [8, 11, 10, 9, 14, 13, 12, 11, 10, 16, 15, 14, 13, 12, 11, 16, 15, 14,
    12, 13]

theorem wb20Moves0_sound : wpVTrace (wpVStart 20) wb20Moves0 = some wb20State0 := by
  decide +kernel

theorem wb20Moves1_sound : wpVTrace wb20State0 wb20Moves1 = some wb20State1 := by
  decide +kernel

theorem wb20Moves2_sound : wpVTrace wb20State1 wb20Moves2 = some wb20State2 := by
  decide +kernel

theorem wb20Moves3_sound : wpVTrace wb20State2 wb20Moves3 = some wb20State3 := by
  decide +kernel

theorem wb20Moves4_sound : wpVTrace wb20State3 wb20Moves4 = some (wpVGoal 20) := by
  decide +kernel

theorem wb20Solvable : pileSolvable 20 (winklerBound 20) := by
  have h3 : wpVTrace wb20State2 (wb20Moves3 ++ (wb20Moves4)) = some (wpVGoal 20) :=
    wpVAppend wb20State2 wb20State3 (wpVGoal 20) wb20Moves3 (wb20Moves4) wb20Moves3_sound wb20Moves4_sound
  have h2 : wpVTrace wb20State1 (wb20Moves2 ++ (wb20Moves3 ++ (wb20Moves4))) = some (wpVGoal 20) :=
    wpVAppend wb20State1 wb20State2 (wpVGoal 20) wb20Moves2 (wb20Moves3 ++ (wb20Moves4)) wb20Moves2_sound h3
  have h1 : wpVTrace wb20State0 (wb20Moves1 ++ (wb20Moves2 ++ (wb20Moves3 ++ (wb20Moves4)))) = some (wpVGoal 20) :=
    wpVAppend wb20State0 wb20State1 (wpVGoal 20) wb20Moves1 (wb20Moves2 ++ (wb20Moves3 ++ (wb20Moves4))) wb20Moves1_sound h2
  have h0 : wpVTrace (wpVStart 20) (wb20Moves0 ++ (wb20Moves1 ++ (wb20Moves2 ++ (wb20Moves3 ++ (wb20Moves4))))) = some (wpVGoal 20) :=
    wpVAppend (wpVStart 20) wb20State0 (wpVGoal 20) wb20Moves0 (wb20Moves1 ++ (wb20Moves2 ++ (wb20Moves3 ++ (wb20Moves4)))) wb20Moves0_sound h1
  have hn : (wb20Moves0 ++ (wb20Moves1 ++ (wb20Moves2 ++ (wb20Moves3 ++ (wb20Moves4))))).length = winklerBound 20 := by decide +kernel
  rw [← hn]
  exact wpVSolvable (wb20Moves0 ++ (wb20Moves1 ++ (wb20Moves2 ++ (wb20Moves3 ++ (wb20Moves4))))) h0
