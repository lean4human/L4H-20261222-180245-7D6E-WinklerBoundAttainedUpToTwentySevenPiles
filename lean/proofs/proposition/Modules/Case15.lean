import Target
import VectorReplay

def wb15Moves0 : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 0, 1, 2, 3,
    4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 1, 2, 3, 4, 5, 6, 7, 8,
    9, 10, 11, 12, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 9,
    8, 7, 6, 5, 4, 3]
def wb15State0 : wpVector 15 :=
  ⟨([(2, 4), (3, 5), (2, 6), (7, 14), (3, 8), (4, 9), (5, 10), (6, 11), (7, 12), (8, 13), (9, 10),
    (11, 14), (12, 13), (1, 1), (0, 0)]).toArray, by decide⟩

def wb15Moves1 : List ℕ :=
  [2, 1, 0, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 8, 7, 6, 5,
    4, 3, 2, 1, 5, 6, 7, 8, 9, 10, 11, 6, 7, 8, 9, 10, 4, 3,
    2, 5, 4, 3, 2, 5, 4, 3, 7, 8, 9, 6, 7, 8, 9, 10, 11, 6,
    7, 8, 9, 10, 5, 6]
def wb15State1 : wpVector 15 :=
  ⟨([(14, 14), (5, 13), (10, 12), (7, 11), (6, 8), (9, 11), (10, 13), (4, 7), (5, 8), (6, 9), (4, 12),
    (3, 3), (2, 2), (1, 1), (0, 0)]).toArray, by decide⟩

def wb15Moves2 : List ℕ :=
  [7, 8, 9, 8, 7, 4, 5, 6, 7, 4, 3, 2, 1, 5, 4, 3, 2, 5,
    6, 3, 4, 5, 6, 7, 8]

theorem wb15Moves0_sound : wpVTrace (wpVStart 15) wb15Moves0 = some wb15State0 := by
  decide +kernel

theorem wb15Moves1_sound : wpVTrace wb15State0 wb15Moves1 = some wb15State1 := by
  decide +kernel

theorem wb15Moves2_sound : wpVTrace wb15State1 wb15Moves2 = some (wpVGoal 15) := by
  decide +kernel

theorem wb15Solvable : pileSolvable 15 (winklerBound 15) := by
  have h1 : wpVTrace wb15State0 (wb15Moves1 ++ (wb15Moves2)) = some (wpVGoal 15) :=
    wpVAppend wb15State0 wb15State1 (wpVGoal 15) wb15Moves1 (wb15Moves2) wb15Moves1_sound wb15Moves2_sound
  have h0 : wpVTrace (wpVStart 15) (wb15Moves0 ++ (wb15Moves1 ++ (wb15Moves2))) = some (wpVGoal 15) :=
    wpVAppend (wpVStart 15) wb15State0 (wpVGoal 15) wb15Moves0 (wb15Moves1 ++ (wb15Moves2)) wb15Moves0_sound h1
  have hn : (wb15Moves0 ++ (wb15Moves1 ++ (wb15Moves2))).length = winklerBound 15 := by decide +kernel
  rw [← hn]
  exact wpVSolvable (wb15Moves0 ++ (wb15Moves1 ++ (wb15Moves2))) h0
