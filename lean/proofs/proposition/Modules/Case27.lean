import Target
import VectorReplay

def wb27Moves0 : List ℕ :=
  [0, 1, 2, 1, 3, 2, 4, 3, 2, 5, 4, 3, 6, 5, 4, 3, 7, 6,
    5, 4, 8, 7, 6, 5, 4, 9, 8, 7, 6, 5, 10, 9, 8, 7, 6, 5,
    11, 10, 9, 8, 7, 6, 12, 11, 10, 9, 8, 7, 6, 13, 12, 11, 10, 9,
    8, 7, 14, 13, 12, 11]
def wb27State0 : wpVector 27 :=
  ⟨([(0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11), (12, 13), (7, 14), (6, 8), (5, 9), (4, 10),
    (11, 15), (3, 12), (2, 13), (1, 14), (0, 15), (16, 16), (17, 17), (18, 18), (19, 19), (20, 20), (21, 21),
    (22, 22), (23, 23), (24, 24), (25, 25), (26, 26)]).toArray, by decide⟩

def wb27Moves1 : List ℕ :=
  [10, 9, 8, 7, 15, 14, 13, 12, 11, 10, 9, 8, 16, 15, 14, 13, 12, 11,
    10, 9, 8, 17, 16, 15, 14, 13, 12, 11, 10, 9, 18, 17, 16, 15, 14, 13,
    12, 11, 10, 9, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 20, 19, 18, 17,
    16, 15, 14, 13, 12, 11]
def wb27State1 : wpVector 27 :=
  ⟨([(0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11), (12, 13), (14, 15), (16, 17), (18, 19), (10, 20),
    (11, 21), (9, 12), (8, 13), (7, 14), (6, 15), (5, 16), (4, 17), (3, 18), (2, 19), (1, 20), (0, 21),
    (22, 22), (23, 23), (24, 24), (25, 25), (26, 26)]).toArray, by decide⟩

def wb27Moves2 : List ℕ :=
  [10, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 22, 21, 20, 19, 18, 17,
    16, 15, 14, 13, 12, 11, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12,
    24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7,
    6, 5, 4, 3, 2, 1]
def wb27State2 : wpVector 27 :=
  ⟨([(0, 1), (3, 25), (2, 5), (4, 7), (6, 9), (8, 11), (10, 13), (12, 15), (14, 17), (16, 19), (18, 21),
    (20, 23), (22, 24), (12, 13), (11, 14), (10, 15), (9, 16), (8, 17), (7, 18), (6, 19), (5, 20), (4, 21),
    (3, 22), (2, 23), (1, 24), (0, 25), (26, 26)]).toArray, by decide⟩

def wb27Moves3 : List ℕ :=
  [0, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 1, 2, 3, 4,
    5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
    23, 24, 25, 4, 11, 10, 8, 5, 2, 1, 6, 9, 7, 8, 3, 9, 10, 7,
    6, 5, 4, 5, 3, 2]
def wb27State3 : wpVector 27 :=
  ⟨([(1, 25), (5, 9), (7, 26), (3, 13), (4, 11), (15, 17), (2, 8), (10, 21), (12, 19), (16, 23), (14, 24),
    (6, 18), (20, 22), (13, 14), (12, 15), (11, 16), (10, 17), (9, 18), (8, 19), (7, 20), (6, 21), (5, 22),
    (4, 23), (3, 24), (2, 25), (1, 26), (0, 0)]).toArray, by decide⟩

def wb27Moves4 : List ℕ :=
  [1, 6, 4, 5, 7, 8, 9, 10, 3, 11, 4, 0, 6, 7, 8, 6, 5, 7,
    9, 6, 10, 4, 5, 7, 3, 8, 2, 3, 9, 8, 4, 7, 1, 2, 3, 2,
    1, 4, 5, 6, 7, 8, 5, 9, 10, 4, 6, 7, 8, 3, 11, 10, 2, 9,
    4, 3, 5, 4, 6, 7]
def wb27State4 : wpVector 27 :=
  ⟨([(25, 26), (23, 24), (21, 22), (17, 19), (15, 18), (9, 13), (11, 16), (12, 14), (7, 10), (8, 20), (5, 6),
    (3, 4), (1, 2), (13, 14), (12, 15), (11, 16), (10, 17), (9, 18), (8, 19), (7, 20), (6, 21), (5, 22),
    (4, 23), (3, 24), (2, 25), (1, 26), (0, 0)]).toArray, by decide⟩

def wb27Moves5 : List ℕ :=
  [8, 5, 6, 7, 6, 5, 4, 3, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21,
    22, 23, 24, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 11, 12, 13,
    14, 15, 16, 17, 18, 19, 20, 21, 22, 11, 12, 13, 14, 15, 16, 17, 18, 19,
    20, 21, 10, 11, 12, 13]
def wb27State5 : wpVector 27 :=
  ⟨([(25, 26), (23, 24), (21, 22), (19, 20), (17, 18), (15, 16), (13, 14), (11, 12), (9, 10), (7, 8), (6, 16),
    (15, 17), (14, 18), (13, 19), (5, 12), (11, 20), (10, 21), (9, 22), (8, 23), (7, 24), (6, 25), (5, 26),
    (4, 4), (3, 3), (2, 2), (1, 1), (0, 0)]).toArray, by decide⟩

def wb27Moves6 : List ℕ :=
  [14, 15, 16, 17, 18, 19, 20, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 9,
    10, 11, 12, 13, 14, 15, 16, 17, 18, 9, 10, 11, 12, 13, 14, 15, 16, 17,
    8, 9, 10, 11, 12, 13, 14, 15, 16, 8, 9, 10, 11, 12, 13, 14, 15, 7,
    8, 9, 10, 11, 12, 13]
def wb27State6 : wpVector 27 :=
  ⟨([(25, 26), (23, 24), (21, 22), (19, 20), (17, 18), (15, 16), (13, 14), (12, 19), (18, 20), (17, 21), (16, 22),
    (15, 23), (14, 24), (13, 25), (11, 12), (11, 26), (10, 10), (9, 9), (8, 8), (7, 7), (6, 6), (5, 5),
    (4, 4), (3, 3), (2, 2), (1, 1), (0, 0)]).toArray, by decide⟩

def wb27Moves7 : List ℕ :=
  [14, 7, 8, 9, 10, 11, 12, 13, 6, 7, 8, 9, 10, 11, 12, 6, 7, 8,
    9, 10, 11, 5, 6, 7, 8, 9, 10, 5, 6, 7, 8, 9, 4, 5, 6, 7,
    8, 4, 5, 6, 7, 3, 4, 5, 6, 3, 4, 5, 2, 3, 4, 2, 3, 1,
    2, 1, 0]

theorem wb27Moves0_sound : wpVTrace (wpVStart 27) wb27Moves0 = some wb27State0 := by
  decide +kernel

theorem wb27Moves1_sound : wpVTrace wb27State0 wb27Moves1 = some wb27State1 := by
  decide +kernel

theorem wb27Moves2_sound : wpVTrace wb27State1 wb27Moves2 = some wb27State2 := by
  decide +kernel

theorem wb27Moves3_sound : wpVTrace wb27State2 wb27Moves3 = some wb27State3 := by
  decide +kernel

theorem wb27Moves4_sound : wpVTrace wb27State3 wb27Moves4 = some wb27State4 := by
  decide +kernel

theorem wb27Moves5_sound : wpVTrace wb27State4 wb27Moves5 = some wb27State5 := by
  decide +kernel

theorem wb27Moves6_sound : wpVTrace wb27State5 wb27Moves6 = some wb27State6 := by
  decide +kernel

theorem wb27Moves7_sound : wpVTrace wb27State6 wb27Moves7 = some (wpVGoal 27) := by
  decide +kernel

theorem wb27Solvable : pileSolvable 27 (winklerBound 27) := by
  have h6 : wpVTrace wb27State5 (wb27Moves6 ++ (wb27Moves7)) = some (wpVGoal 27) :=
    wpVAppend wb27State5 wb27State6 (wpVGoal 27) wb27Moves6 (wb27Moves7) wb27Moves6_sound wb27Moves7_sound
  have h5 : wpVTrace wb27State4 (wb27Moves5 ++ (wb27Moves6 ++ (wb27Moves7))) = some (wpVGoal 27) :=
    wpVAppend wb27State4 wb27State5 (wpVGoal 27) wb27Moves5 (wb27Moves6 ++ (wb27Moves7)) wb27Moves5_sound h6
  have h4 : wpVTrace wb27State3 (wb27Moves4 ++ (wb27Moves5 ++ (wb27Moves6 ++ (wb27Moves7)))) = some (wpVGoal 27) :=
    wpVAppend wb27State3 wb27State4 (wpVGoal 27) wb27Moves4 (wb27Moves5 ++ (wb27Moves6 ++ (wb27Moves7))) wb27Moves4_sound h5
  have h3 : wpVTrace wb27State2 (wb27Moves3 ++ (wb27Moves4 ++ (wb27Moves5 ++ (wb27Moves6 ++ (wb27Moves7))))) = some (wpVGoal 27) :=
    wpVAppend wb27State2 wb27State3 (wpVGoal 27) wb27Moves3 (wb27Moves4 ++ (wb27Moves5 ++ (wb27Moves6 ++ (wb27Moves7)))) wb27Moves3_sound h4
  have h2 : wpVTrace wb27State1 (wb27Moves2 ++ (wb27Moves3 ++ (wb27Moves4 ++ (wb27Moves5 ++ (wb27Moves6 ++ (wb27Moves7)))))) = some (wpVGoal 27) :=
    wpVAppend wb27State1 wb27State2 (wpVGoal 27) wb27Moves2 (wb27Moves3 ++ (wb27Moves4 ++ (wb27Moves5 ++ (wb27Moves6 ++ (wb27Moves7))))) wb27Moves2_sound h3
  have h1 : wpVTrace wb27State0 (wb27Moves1 ++ (wb27Moves2 ++ (wb27Moves3 ++ (wb27Moves4 ++ (wb27Moves5 ++ (wb27Moves6 ++ (wb27Moves7))))))) = some (wpVGoal 27) :=
    wpVAppend wb27State0 wb27State1 (wpVGoal 27) wb27Moves1 (wb27Moves2 ++ (wb27Moves3 ++ (wb27Moves4 ++ (wb27Moves5 ++ (wb27Moves6 ++ (wb27Moves7)))))) wb27Moves1_sound h2
  have h0 : wpVTrace (wpVStart 27) (wb27Moves0 ++ (wb27Moves1 ++ (wb27Moves2 ++ (wb27Moves3 ++ (wb27Moves4 ++ (wb27Moves5 ++ (wb27Moves6 ++ (wb27Moves7)))))))) = some (wpVGoal 27) :=
    wpVAppend (wpVStart 27) wb27State0 (wpVGoal 27) wb27Moves0 (wb27Moves1 ++ (wb27Moves2 ++ (wb27Moves3 ++ (wb27Moves4 ++ (wb27Moves5 ++ (wb27Moves6 ++ (wb27Moves7))))))) wb27Moves0_sound h1
  have hn : (wb27Moves0 ++ (wb27Moves1 ++ (wb27Moves2 ++ (wb27Moves3 ++ (wb27Moves4 ++ (wb27Moves5 ++ (wb27Moves6 ++ (wb27Moves7)))))))).length = winklerBound 27 := by decide +kernel
  rw [← hn]
  exact wpVSolvable (wb27Moves0 ++ (wb27Moves1 ++ (wb27Moves2 ++ (wb27Moves3 ++ (wb27Moves4 ++ (wb27Moves5 ++ (wb27Moves6 ++ (wb27Moves7)))))))) h0
