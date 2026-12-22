import Target
import VectorReplay

def wb17Moves0 : List ℕ :=
  [0, 1, 2, 1, 3, 2, 4, 3, 2, 5, 4, 3, 6, 5, 4, 3, 7, 6,
    5, 4, 8, 7, 6, 5, 4, 9, 8, 7, 6, 5, 10, 9, 8, 7, 6, 5,
    11, 10, 9, 8, 7, 6, 12, 11, 10, 9, 8, 7, 6, 13, 12, 11, 10, 9,
    8, 7, 14, 13, 12, 11]
def wb17State0 : wpVector 17 :=
  ⟨([(0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11), (12, 13), (7, 14), (6, 8), (5, 9), (4, 10),
    (11, 15), (3, 12), (2, 13), (1, 14), (0, 15), (16, 16)]).toArray, by decide⟩

def wb17Moves1 : List ℕ :=
  [10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 5, 4, 3, 2, 1, 4, 3,
    2, 3, 6, 5, 4, 5, 6, 15, 14, 13, 12, 11, 10, 9, 8, 7, 8, 9,
    10, 11, 12, 13, 14, 15, 6, 5, 4, 5, 6, 3, 2, 3, 4, 1, 2, 3,
    4, 5, 0, 1, 2, 3]
def wb17State1 : wpVector 17 :=
  ⟨([(15, 16), (13, 14), (11, 12), (9, 10), (1, 7), (5, 8), (3, 6), (2, 4), (8, 9), (7, 10), (6, 11),
    (5, 12), (4, 13), (3, 14), (2, 15), (1, 16), (0, 0)]).toArray, by decide⟩

def wb17Moves2 : List ℕ :=
  [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 7, 8, 9, 10, 11, 12, 13,
    6, 7, 8, 9, 10, 11, 12, 6, 7, 8, 9, 10, 11, 5, 6, 7, 8, 9,
    10, 5, 6, 7, 8, 9, 4, 5, 6, 7, 8, 4, 5, 6, 7, 3, 4, 5,
    6, 3, 4, 5, 2, 3]
def wb17State2 : wpVector 17 :=
  ⟨([(15, 16), (13, 14), (12, 14), (13, 15), (11, 12), (11, 16), (10, 10), (9, 9), (8, 8), (7, 7), (6, 6),
    (5, 5), (4, 4), (3, 3), (2, 2), (1, 1), (0, 0)]).toArray, by decide⟩

def wb17Moves3 : List ℕ :=
  [4, 2, 3, 1, 2, 1, 0]

theorem wb17Moves0_sound : wpVTrace (wpVStart 17) wb17Moves0 = some wb17State0 := by
  decide +kernel

theorem wb17Moves1_sound : wpVTrace wb17State0 wb17Moves1 = some wb17State1 := by
  decide +kernel

theorem wb17Moves2_sound : wpVTrace wb17State1 wb17Moves2 = some wb17State2 := by
  decide +kernel

theorem wb17Moves3_sound : wpVTrace wb17State2 wb17Moves3 = some (wpVGoal 17) := by
  decide +kernel

theorem wb17Solvable : pileSolvable 17 (winklerBound 17) := by
  have h2 : wpVTrace wb17State1 (wb17Moves2 ++ (wb17Moves3)) = some (wpVGoal 17) :=
    wpVAppend wb17State1 wb17State2 (wpVGoal 17) wb17Moves2 (wb17Moves3) wb17Moves2_sound wb17Moves3_sound
  have h1 : wpVTrace wb17State0 (wb17Moves1 ++ (wb17Moves2 ++ (wb17Moves3))) = some (wpVGoal 17) :=
    wpVAppend wb17State0 wb17State1 (wpVGoal 17) wb17Moves1 (wb17Moves2 ++ (wb17Moves3)) wb17Moves1_sound h2
  have h0 : wpVTrace (wpVStart 17) (wb17Moves0 ++ (wb17Moves1 ++ (wb17Moves2 ++ (wb17Moves3)))) = some (wpVGoal 17) :=
    wpVAppend (wpVStart 17) wb17State0 (wpVGoal 17) wb17Moves0 (wb17Moves1 ++ (wb17Moves2 ++ (wb17Moves3))) wb17Moves0_sound h1
  have hn : (wb17Moves0 ++ (wb17Moves1 ++ (wb17Moves2 ++ (wb17Moves3)))).length = winklerBound 17 := by decide +kernel
  rw [← hn]
  exact wpVSolvable (wb17Moves0 ++ (wb17Moves1 ++ (wb17Moves2 ++ (wb17Moves3)))) h0
