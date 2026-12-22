import Target
import VectorReplay

def wb25Moves0 : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
    18, 19, 20, 21, 22, 23, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12,
    11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 1, 2, 3, 4, 5, 6,
    7, 8, 9, 10, 11, 12]
def wb25State0 : wpVector 25 :=
  ⟨([(1, 24), (2, 3), (1, 4), (2, 5), (3, 6), (4, 7), (5, 8), (6, 9), (7, 10), (8, 11), (9, 12),
    (10, 13), (11, 14), (0, 12), (13, 15), (14, 16), (15, 17), (16, 18), (17, 19), (18, 20), (19, 21), (20, 22),
    (21, 23), (22, 24), (0, 23)]).toArray, by decide⟩

def wb25Moves1 : List ℕ :=
  [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 21, 20, 19, 18, 17, 16, 15,
    14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 3, 4, 5,
    6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 1,
    2, 3, 4, 5, 6, 7]
def wb25State1 : wpVector 25 :=
  ⟨([(24, 24), (3, 4), (2, 6), (5, 7), (2, 8), (3, 9), (4, 10), (5, 11), (1, 6), (7, 12), (8, 13),
    (9, 14), (10, 15), (11, 16), (12, 17), (13, 18), (14, 19), (15, 20), (16, 21), (17, 22), (18, 23), (19, 21),
    (20, 23), (1, 22), (0, 0)]).toArray, by decide⟩

def wb25Moves2 : List ℕ :=
  [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 4, 5, 6,
    7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 2, 3, 4,
    5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 5,
    6, 7, 8, 9, 10, 11]
def wb25State2 : wpVector 25 :=
  ⟨([(24, 24), (3, 4), (6, 7), (5, 9), (8, 10), (11, 12), (4, 13), (5, 14), (6, 15), (7, 16), (8, 17),
    (9, 18), (3, 10), (11, 19), (12, 20), (13, 21), (14, 22), (15, 23), (16, 21), (17, 23), (18, 22), (19, 20),
    (2, 2), (1, 1), (0, 0)]).toArray, by decide⟩

def wb25Moves3 : List ℕ :=
  [12, 13, 14, 15, 16, 17, 18, 19, 20, 1, 2, 3, 4, 5, 6, 7, 8, 9,
    10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 14, 13, 12, 11, 10, 9, 8,
    7, 6, 5, 4, 3, 2, 1, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6,
    5, 4, 3, 2, 1, 13]
def wb25State3 : wpVector 25 :=
  ⟨([(24, 24), (23, 23), (7, 9), (4, 10), (6, 12), (5, 13), (8, 14), (11, 15), (4, 16), (5, 17), (6, 18),
    (7, 19), (8, 20), (21, 22), (9, 10), (11, 13), (12, 21), (14, 15), (16, 22), (17, 20), (18, 19), (3, 3),
    (2, 2), (1, 1), (0, 0)]).toArray, by decide⟩

def wb25Moves4 : List ℕ :=
  [12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 17, 16, 15, 14, 13, 12, 11,
    10, 9, 8, 7, 6, 5, 4, 3, 2, 10, 11, 12, 13, 14, 15, 16, 17, 18,
    19, 11, 10, 9, 8, 7, 6, 5, 4, 3, 10, 9, 8, 7, 6, 5, 4, 12,
    13, 14, 15, 16, 17, 18]
def wb25State4 : wpVector 25 :=
  ⟨([(24, 24), (23, 23), (22, 22), (10, 21), (12, 20), (9, 13), (7, 14), (4, 15), (6, 16), (5, 17), (8, 19),
    (11, 18), (6, 10), (7, 13), (8, 21), (9, 15), (11, 16), (12, 20), (14, 19), (5, 17), (4, 18), (3, 3),
    (2, 2), (1, 1), (0, 0)]).toArray, by decide⟩

def wb25Moves5 : List ℕ :=
  [13, 14, 15, 16, 17, 9, 8, 7, 6, 5, 12, 10, 9, 8, 7, 6, 13, 11,
    10, 9, 8, 7, 6, 5, 4, 3, 14, 12, 11, 10, 15, 14, 13, 12, 11, 10,
    9, 8, 7, 6, 5, 4, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5,
    13, 12, 11, 10, 7, 8]
def wb25State5 : wpVector 25 :=
  ⟨([(24, 24), (23, 23), (22, 22), (21, 21), (20, 20), (19, 19), (10, 18), (15, 16), (13, 17), (12, 14), (15, 16),
    (9, 11), (7, 10), (8, 13), (4, 6), (5, 9), (8, 11), (6, 12), (7, 14), (5, 17), (4, 18), (3, 3),
    (2, 2), (1, 1), (0, 0)]).toArray, by decide⟩

def wb25Moves6 : List ℕ :=
  [9, 15, 14, 16, 15, 14, 17, 16, 15, 12, 13, 14, 17, 18, 19, 18, 17, 16,
    15, 17, 16, 13, 14, 15, 11, 12, 13, 14, 12, 11, 10, 9, 8, 7, 6, 7,
    8, 9, 13, 12, 11, 10, 9, 8, 7, 11, 12, 13, 10]

theorem wb25Moves0_sound : wpVTrace (wpVStart 25) wb25Moves0 = some wb25State0 := by
  decide +kernel

theorem wb25Moves1_sound : wpVTrace wb25State0 wb25Moves1 = some wb25State1 := by
  decide +kernel

theorem wb25Moves2_sound : wpVTrace wb25State1 wb25Moves2 = some wb25State2 := by
  decide +kernel

theorem wb25Moves3_sound : wpVTrace wb25State2 wb25Moves3 = some wb25State3 := by
  decide +kernel

theorem wb25Moves4_sound : wpVTrace wb25State3 wb25Moves4 = some wb25State4 := by
  decide +kernel

theorem wb25Moves5_sound : wpVTrace wb25State4 wb25Moves5 = some wb25State5 := by
  decide +kernel

theorem wb25Moves6_sound : wpVTrace wb25State5 wb25Moves6 = some (wpVGoal 25) := by
  decide +kernel

theorem wb25Solvable : pileSolvable 25 (winklerBound 25) := by
  have h5 : wpVTrace wb25State4 (wb25Moves5 ++ (wb25Moves6)) = some (wpVGoal 25) :=
    wpVAppend wb25State4 wb25State5 (wpVGoal 25) wb25Moves5 (wb25Moves6) wb25Moves5_sound wb25Moves6_sound
  have h4 : wpVTrace wb25State3 (wb25Moves4 ++ (wb25Moves5 ++ (wb25Moves6))) = some (wpVGoal 25) :=
    wpVAppend wb25State3 wb25State4 (wpVGoal 25) wb25Moves4 (wb25Moves5 ++ (wb25Moves6)) wb25Moves4_sound h5
  have h3 : wpVTrace wb25State2 (wb25Moves3 ++ (wb25Moves4 ++ (wb25Moves5 ++ (wb25Moves6)))) = some (wpVGoal 25) :=
    wpVAppend wb25State2 wb25State3 (wpVGoal 25) wb25Moves3 (wb25Moves4 ++ (wb25Moves5 ++ (wb25Moves6))) wb25Moves3_sound h4
  have h2 : wpVTrace wb25State1 (wb25Moves2 ++ (wb25Moves3 ++ (wb25Moves4 ++ (wb25Moves5 ++ (wb25Moves6))))) = some (wpVGoal 25) :=
    wpVAppend wb25State1 wb25State2 (wpVGoal 25) wb25Moves2 (wb25Moves3 ++ (wb25Moves4 ++ (wb25Moves5 ++ (wb25Moves6)))) wb25Moves2_sound h3
  have h1 : wpVTrace wb25State0 (wb25Moves1 ++ (wb25Moves2 ++ (wb25Moves3 ++ (wb25Moves4 ++ (wb25Moves5 ++ (wb25Moves6)))))) = some (wpVGoal 25) :=
    wpVAppend wb25State0 wb25State1 (wpVGoal 25) wb25Moves1 (wb25Moves2 ++ (wb25Moves3 ++ (wb25Moves4 ++ (wb25Moves5 ++ (wb25Moves6))))) wb25Moves1_sound h2
  have h0 : wpVTrace (wpVStart 25) (wb25Moves0 ++ (wb25Moves1 ++ (wb25Moves2 ++ (wb25Moves3 ++ (wb25Moves4 ++ (wb25Moves5 ++ (wb25Moves6))))))) = some (wpVGoal 25) :=
    wpVAppend (wpVStart 25) wb25State0 (wpVGoal 25) wb25Moves0 (wb25Moves1 ++ (wb25Moves2 ++ (wb25Moves3 ++ (wb25Moves4 ++ (wb25Moves5 ++ (wb25Moves6)))))) wb25Moves0_sound h1
  have hn : (wb25Moves0 ++ (wb25Moves1 ++ (wb25Moves2 ++ (wb25Moves3 ++ (wb25Moves4 ++ (wb25Moves5 ++ (wb25Moves6))))))).length = winklerBound 25 := by decide +kernel
  rw [← hn]
  exact wpVSolvable (wb25Moves0 ++ (wb25Moves1 ++ (wb25Moves2 ++ (wb25Moves3 ++ (wb25Moves4 ++ (wb25Moves5 ++ (wb25Moves6))))))) h0
