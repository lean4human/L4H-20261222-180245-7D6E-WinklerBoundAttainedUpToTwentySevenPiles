import Target
import VectorReplay

def wb22Moves0 : List ℕ :=
  [20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3,
    2, 1, 0, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6,
    5, 4, 3, 2, 1, 0, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9,
    8, 7, 6, 5, 4, 3]
def wb22State0 : wpVector 22 :=
  ⟨([(21, 21), (0, 1), (0, 2), (3, 20), (1, 4), (2, 5), (3, 6), (4, 7), (5, 8), (6, 9), (7, 10),
    (8, 11), (9, 12), (10, 13), (11, 14), (12, 15), (13, 16), (14, 17), (15, 18), (16, 19), (17, 20), (18, 19)]).toArray, by decide⟩

def wb22Moves1 : List ℕ :=
  [2, 1, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5,
    4, 3, 2, 1, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5,
    4, 3, 2, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5,
    4, 3, 2, 17, 16, 15]
def wb22State1 : wpVector 22 :=
  ⟨([(21, 21), (20, 20), (19, 19), (2, 3), (1, 4), (0, 5), (0, 6), (1, 7), (2, 8), (3, 9), (4, 10),
    (5, 11), (6, 12), (7, 13), (8, 14), (15, 18), (9, 16), (10, 17), (11, 12), (13, 15), (14, 16), (17, 18)]).toArray, by decide⟩

def wb22Moves2 : List ℕ :=
  [14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 20, 19, 18, 17, 16, 15,
    14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 16, 15, 14, 13, 12, 11,
    10, 9, 8, 7, 6, 5, 4, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10,
    9, 8, 7, 6, 5, 4]
def wb22State2 : wpVector 22 :=
  ⟨([(21, 21), (20, 20), (19, 19), (18, 18), (17, 17), (4, 5), (3, 6), (2, 7), (1, 8), (0, 9), (0, 10),
    (1, 11), (2, 12), (3, 13), (4, 14), (5, 15), (6, 16), (7, 9), (8, 12), (10, 15), (11, 16), (13, 14)]).toArray, by decide⟩

def wb22Moves3 : List ℕ :=
  [15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 11, 12, 13, 14, 15, 16, 17,
    18, 19, 20, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 12, 13, 14, 15,
    16, 17, 18, 19, 13, 14, 15, 16, 17, 18, 14, 15, 16, 17, 10, 11, 9, 10,
    11, 8, 9, 10, 13, 12]
def wb22State3 : wpVector 22 :=
  ⟨([(21, 21), (20, 20), (19, 19), (18, 18), (17, 17), (5, 16), (4, 6), (3, 7), (8, 13), (9, 15), (12, 14),
    (2, 11), (10, 15), (1, 9), (6, 12), (4, 16), (5, 14), (7, 13), (3, 8), (2, 10), (1, 11), (0, 0)]).toArray, by decide⟩

def wb22Moves4 : List ℕ :=
  [11, 13, 14, 15, 16, 17, 18, 19, 12, 13, 14, 15, 16, 17, 18, 7, 8, 9,
    10, 11, 12, 13, 14, 15, 16, 17, 7, 8, 9, 6, 7, 8, 9, 10, 11, 12,
    13, 10, 9, 8, 7, 6, 5, 11, 10, 9, 12, 11, 10, 7, 8, 9, 15, 14,
    16, 15, 14, 13, 6, 7]
def wb22State4 : wpVector 22 :=
  ⟨([(21, 21), (20, 20), (19, 19), (18, 18), (17, 17), (16, 16), (15, 15), (14, 14), (5, 13), (12, 13), (6, 12),
    (8, 11), (9, 10), (9, 11), (7, 10), (6, 8), (4, 5), (4, 7), (3, 3), (2, 2), (1, 1), (0, 0)]).toArray, by decide⟩

def wb22Moves5 : List ℕ :=
  [8, 9, 10, 11, 12, 13, 14, 11, 10, 12, 11, 16, 15, 12, 13, 14]

theorem wb22Moves0_sound : wpVTrace (wpVStart 22) wb22Moves0 = some wb22State0 := by
  decide +kernel

theorem wb22Moves1_sound : wpVTrace wb22State0 wb22Moves1 = some wb22State1 := by
  decide +kernel

theorem wb22Moves2_sound : wpVTrace wb22State1 wb22Moves2 = some wb22State2 := by
  decide +kernel

theorem wb22Moves3_sound : wpVTrace wb22State2 wb22Moves3 = some wb22State3 := by
  decide +kernel

theorem wb22Moves4_sound : wpVTrace wb22State3 wb22Moves4 = some wb22State4 := by
  decide +kernel

theorem wb22Moves5_sound : wpVTrace wb22State4 wb22Moves5 = some (wpVGoal 22) := by
  decide +kernel

theorem wb22Solvable : pileSolvable 22 (winklerBound 22) := by
  have h4 : wpVTrace wb22State3 (wb22Moves4 ++ (wb22Moves5)) = some (wpVGoal 22) :=
    wpVAppend wb22State3 wb22State4 (wpVGoal 22) wb22Moves4 (wb22Moves5) wb22Moves4_sound wb22Moves5_sound
  have h3 : wpVTrace wb22State2 (wb22Moves3 ++ (wb22Moves4 ++ (wb22Moves5))) = some (wpVGoal 22) :=
    wpVAppend wb22State2 wb22State3 (wpVGoal 22) wb22Moves3 (wb22Moves4 ++ (wb22Moves5)) wb22Moves3_sound h4
  have h2 : wpVTrace wb22State1 (wb22Moves2 ++ (wb22Moves3 ++ (wb22Moves4 ++ (wb22Moves5)))) = some (wpVGoal 22) :=
    wpVAppend wb22State1 wb22State2 (wpVGoal 22) wb22Moves2 (wb22Moves3 ++ (wb22Moves4 ++ (wb22Moves5))) wb22Moves2_sound h3
  have h1 : wpVTrace wb22State0 (wb22Moves1 ++ (wb22Moves2 ++ (wb22Moves3 ++ (wb22Moves4 ++ (wb22Moves5))))) = some (wpVGoal 22) :=
    wpVAppend wb22State0 wb22State1 (wpVGoal 22) wb22Moves1 (wb22Moves2 ++ (wb22Moves3 ++ (wb22Moves4 ++ (wb22Moves5)))) wb22Moves1_sound h2
  have h0 : wpVTrace (wpVStart 22) (wb22Moves0 ++ (wb22Moves1 ++ (wb22Moves2 ++ (wb22Moves3 ++ (wb22Moves4 ++ (wb22Moves5)))))) = some (wpVGoal 22) :=
    wpVAppend (wpVStart 22) wb22State0 (wpVGoal 22) wb22Moves0 (wb22Moves1 ++ (wb22Moves2 ++ (wb22Moves3 ++ (wb22Moves4 ++ (wb22Moves5))))) wb22Moves0_sound h1
  have hn : (wb22Moves0 ++ (wb22Moves1 ++ (wb22Moves2 ++ (wb22Moves3 ++ (wb22Moves4 ++ (wb22Moves5)))))).length = winklerBound 22 := by decide +kernel
  rw [← hn]
  exact wpVSolvable (wb22Moves0 ++ (wb22Moves1 ++ (wb22Moves2 ++ (wb22Moves3 ++ (wb22Moves4 ++ (wb22Moves5)))))) h0
