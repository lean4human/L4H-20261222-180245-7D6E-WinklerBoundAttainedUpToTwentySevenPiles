import Target
import VectorReplay

def wb23Moves0 : List ℕ :=
  [21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4,
    3, 2, 1, 0, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8,
    7, 6, 5, 4, 3, 2, 1, 0, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11,
    10, 9, 8, 7, 6, 5]
def wb23State0 : wpVector 23 :=
  ⟨([(22, 22), (0, 1), (0, 2), (1, 3), (2, 4), (5, 21), (3, 6), (4, 7), (5, 8), (6, 9), (7, 10),
    (8, 11), (9, 12), (10, 13), (11, 14), (12, 15), (13, 16), (14, 17), (15, 18), (16, 19), (17, 20), (18, 19),
    (20, 21)]).toArray, by decide⟩

def wb23Moves1 : List ℕ :=
  [4, 3, 2, 1, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8,
    7, 6, 5, 4, 3, 2, 1, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9,
    8, 7, 6, 5, 4, 3, 2, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11,
    10, 9, 8, 7, 6, 5]
def wb23State1 : wpVector 23 :=
  ⟨([(22, 22), (21, 21), (2, 20), (1, 3), (0, 4), (5, 20), (0, 6), (1, 7), (2, 8), (3, 9), (4, 10),
    (5, 11), (6, 12), (7, 13), (8, 14), (9, 15), (10, 16), (11, 17), (12, 18), (13, 19), (14, 16), (15, 19),
    (17, 18)]).toArray, by decide⟩

def wb23Moves2 : List ℕ :=
  [4, 3, 2, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4,
    3, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4,
    3, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 21, 20, 19,
    18, 17, 16, 15, 14, 13]
def wb23State2 : wpVector 23 :=
  ⟨([(22, 22), (21, 21), (20, 20), (19, 19), (4, 18), (3, 5), (2, 6), (1, 7), (0, 8), (0, 9), (1, 10),
    (2, 11), (3, 12), (13, 18), (4, 14), (5, 15), (6, 16), (7, 17), (8, 10), (9, 13), (11, 16), (12, 15),
    (14, 17)]).toArray, by decide⟩

def wb23Moves3 : List ℕ :=
  [12, 11, 10, 9, 8, 7, 6, 5, 4, 16, 15, 14, 13, 12, 11, 10, 9, 8,
    7, 6, 5, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 10, 11, 12, 13,
    14, 15, 16, 17, 18, 19, 20, 21, 12, 13, 14, 15, 16, 17, 18, 19, 20, 9,
    10, 11, 12, 13, 14, 15]
def wb23State3 : wpVector 23 :=
  ⟨([(22, 22), (21, 21), (20, 20), (19, 19), (18, 18), (5, 17), (4, 6), (3, 7), (2, 8), (9, 12), (10, 13),
    (11, 15), (14, 16), (2, 7), (3, 10), (4, 13), (1, 5), (6, 16), (8, 15), (9, 17), (11, 14), (1, 12),
    (0, 0)]).toArray, by decide⟩

def wb23Moves4 : List ℕ :=
  [16, 17, 18, 19, 20, 13, 14, 15, 16, 17, 18, 19, 11, 10, 9, 8, 7, 6,
    14, 15, 16, 17, 18, 10, 9, 8, 7, 11, 10, 9, 8, 15, 16, 17, 13, 14,
    13, 12, 11, 10, 9, 8, 7, 6, 5, 12, 13, 14, 15, 16, 17, 18, 19, 11,
    12, 13, 14, 15, 16, 17]
def wb23State4 : wpVector 23 :=
  ⟨([(22, 22), (21, 21), (20, 20), (19, 19), (18, 18), (17, 17), (5, 16), (6, 15), (7, 14), (8, 12), (4, 13),
    (10, 16), (11, 13), (9, 15), (10, 14), (7, 12), (5, 8), (6, 9), (3, 4), (3, 11), (2, 2), (1, 1),
    (0, 0)]).toArray, by decide⟩

def wb23Moves5 : List ℕ :=
  [18, 10, 11, 12, 13, 14, 15, 16, 17, 9, 8, 7, 6, 11, 10, 9, 8, 7,
    9, 10, 11, 12, 13, 11, 10, 9, 8, 16, 15, 14, 12, 11, 13, 12, 9, 10,
    11, 13, 12, 15, 14, 13, 14, 15, 16]

theorem wb23Moves0_sound : wpVTrace (wpVStart 23) wb23Moves0 = some wb23State0 := by
  decide +kernel

theorem wb23Moves1_sound : wpVTrace wb23State0 wb23Moves1 = some wb23State1 := by
  decide +kernel

theorem wb23Moves2_sound : wpVTrace wb23State1 wb23Moves2 = some wb23State2 := by
  decide +kernel

theorem wb23Moves3_sound : wpVTrace wb23State2 wb23Moves3 = some wb23State3 := by
  decide +kernel

theorem wb23Moves4_sound : wpVTrace wb23State3 wb23Moves4 = some wb23State4 := by
  decide +kernel

theorem wb23Moves5_sound : wpVTrace wb23State4 wb23Moves5 = some (wpVGoal 23) := by
  decide +kernel

theorem wb23Solvable : pileSolvable 23 (winklerBound 23) := by
  have h4 : wpVTrace wb23State3 (wb23Moves4 ++ (wb23Moves5)) = some (wpVGoal 23) :=
    wpVAppend wb23State3 wb23State4 (wpVGoal 23) wb23Moves4 (wb23Moves5) wb23Moves4_sound wb23Moves5_sound
  have h3 : wpVTrace wb23State2 (wb23Moves3 ++ (wb23Moves4 ++ (wb23Moves5))) = some (wpVGoal 23) :=
    wpVAppend wb23State2 wb23State3 (wpVGoal 23) wb23Moves3 (wb23Moves4 ++ (wb23Moves5)) wb23Moves3_sound h4
  have h2 : wpVTrace wb23State1 (wb23Moves2 ++ (wb23Moves3 ++ (wb23Moves4 ++ (wb23Moves5)))) = some (wpVGoal 23) :=
    wpVAppend wb23State1 wb23State2 (wpVGoal 23) wb23Moves2 (wb23Moves3 ++ (wb23Moves4 ++ (wb23Moves5))) wb23Moves2_sound h3
  have h1 : wpVTrace wb23State0 (wb23Moves1 ++ (wb23Moves2 ++ (wb23Moves3 ++ (wb23Moves4 ++ (wb23Moves5))))) = some (wpVGoal 23) :=
    wpVAppend wb23State0 wb23State1 (wpVGoal 23) wb23Moves1 (wb23Moves2 ++ (wb23Moves3 ++ (wb23Moves4 ++ (wb23Moves5)))) wb23Moves1_sound h2
  have h0 : wpVTrace (wpVStart 23) (wb23Moves0 ++ (wb23Moves1 ++ (wb23Moves2 ++ (wb23Moves3 ++ (wb23Moves4 ++ (wb23Moves5)))))) = some (wpVGoal 23) :=
    wpVAppend (wpVStart 23) wb23State0 (wpVGoal 23) wb23Moves0 (wb23Moves1 ++ (wb23Moves2 ++ (wb23Moves3 ++ (wb23Moves4 ++ (wb23Moves5))))) wb23Moves0_sound h1
  have hn : (wb23Moves0 ++ (wb23Moves1 ++ (wb23Moves2 ++ (wb23Moves3 ++ (wb23Moves4 ++ (wb23Moves5)))))).length = winklerBound 23 := by decide +kernel
  rw [← hn]
  exact wpVSolvable (wb23Moves0 ++ (wb23Moves1 ++ (wb23Moves2 ++ (wb23Moves3 ++ (wb23Moves4 ++ (wb23Moves5)))))) h0
