import Target
import VectorReplay

def wb19Moves0 : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 0,
    1, 2, 3, 4, 5, 6]
def wb19State0 : wpVector 19 :=
  ⟨([(3, 4), (2, 5), (2, 6), (3, 7), (4, 8), (5, 9), (6, 10), (1, 7), (8, 11), (9, 12), (10, 13),
    (11, 14), (12, 15), (13, 16), (14, 17), (15, 18), (16, 18), (1, 17), (0, 0)]).toArray, by decide⟩

def wb19Moves1 : List ℕ :=
  [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 13, 12, 11, 10, 9, 8, 7, 6,
    5, 4, 3, 2, 1, 0, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3,
    2, 1, 0, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 15, 14, 13,
    12, 11, 10, 9, 8, 7]
def wb19State1 : wpVector 19 :=
  ⟨([(18, 18), (5, 17), (4, 6), (3, 7), (2, 8), (2, 9), (3, 10), (11, 17), (4, 12), (5, 13), (6, 14),
    (7, 15), (8, 16), (9, 11), (10, 14), (12, 15), (13, 16), (1, 1), (0, 0)]).toArray, by decide⟩

def wb19Moves2 : List ℕ :=
  [6, 5, 4, 3, 2, 1, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 7, 8,
    9, 10, 11, 12, 13, 14, 15, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 8,
    9, 10, 11, 12, 13, 14, 9, 10, 11, 12, 13, 10, 11, 12, 9, 7, 5, 6,
    7, 8, 9, 10, 11, 12]
def wb19State2 : wpVector 19 :=
  ⟨([(18, 18), (17, 17), (6, 16), (5, 7), (4, 8), (9, 12), (10, 15), (13, 14), (11, 15), (11, 14), (8, 16),
    (6, 13), (7, 9), (3, 5), (4, 10), (3, 12), (2, 2), (1, 1), (0, 0)]).toArray, by decide⟩

def wb19Moves3 : List ℕ :=
  [13, 14, 5, 4, 3, 6, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13, 5, 6,
    7, 8, 9, 10, 11, 12, 7, 6, 5, 4, 3, 2, 5, 4, 3, 6, 5, 4,
    8, 7, 6, 5, 11, 10, 7, 8, 9, 10, 8, 7, 6, 7, 9, 8, 9, 10,
    11]

theorem wb19Moves0_sound : wpVTrace (wpVStart 19) wb19Moves0 = some wb19State0 := by
  decide +kernel

theorem wb19Moves1_sound : wpVTrace wb19State0 wb19Moves1 = some wb19State1 := by
  decide +kernel

theorem wb19Moves2_sound : wpVTrace wb19State1 wb19Moves2 = some wb19State2 := by
  decide +kernel

theorem wb19Moves3_sound : wpVTrace wb19State2 wb19Moves3 = some (wpVGoal 19) := by
  decide +kernel

theorem wb19Solvable : pileSolvable 19 (winklerBound 19) := by
  have h2 : wpVTrace wb19State1 (wb19Moves2 ++ (wb19Moves3)) = some (wpVGoal 19) :=
    wpVAppend wb19State1 wb19State2 (wpVGoal 19) wb19Moves2 (wb19Moves3) wb19Moves2_sound wb19Moves3_sound
  have h1 : wpVTrace wb19State0 (wb19Moves1 ++ (wb19Moves2 ++ (wb19Moves3))) = some (wpVGoal 19) :=
    wpVAppend wb19State0 wb19State1 (wpVGoal 19) wb19Moves1 (wb19Moves2 ++ (wb19Moves3)) wb19Moves1_sound h2
  have h0 : wpVTrace (wpVStart 19) (wb19Moves0 ++ (wb19Moves1 ++ (wb19Moves2 ++ (wb19Moves3)))) = some (wpVGoal 19) :=
    wpVAppend (wpVStart 19) wb19State0 (wpVGoal 19) wb19Moves0 (wb19Moves1 ++ (wb19Moves2 ++ (wb19Moves3))) wb19Moves0_sound h1
  have hn : (wb19Moves0 ++ (wb19Moves1 ++ (wb19Moves2 ++ (wb19Moves3)))).length = winklerBound 19 := by decide +kernel
  rw [← hn]
  exact wpVSolvable (wb19Moves0 ++ (wb19Moves1 ++ (wb19Moves2 ++ (wb19Moves3)))) h0
