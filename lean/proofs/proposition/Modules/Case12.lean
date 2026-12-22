import Target
import VectorReplay

def wb12Moves0 : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 0, 1, 2, 3, 4, 5, 6,
    7, 8, 9, 10, 8, 7, 6, 5, 4, 3, 2, 1, 0, 9, 8, 7, 6, 5,
    4, 3, 2, 1, 0, 7, 6, 5, 4, 3, 2, 1, 6, 5, 4, 3, 2, 5,
    4, 3, 9, 8, 7, 6]
def wb12State0 : wpVector 12 :=
  ⟨([(11, 11), (3, 10), (4, 9), (5, 8), (2, 6), (1, 7), (2, 10), (1, 4), (3, 6), (5, 9), (7, 8),
    (0, 0)]).toArray, by decide⟩

def wb12Moves1 : List ℕ :=
  [5, 4, 3, 2, 1, 7, 8, 9, 6, 7, 8, 9, 6, 5, 4, 3, 2, 7,
    6, 5, 4, 3, 8, 7, 4, 5, 6, 5, 4, 8, 7, 6]

theorem wb12Moves0_sound : wpVTrace (wpVStart 12) wb12Moves0 = some wb12State0 := by
  decide +kernel

theorem wb12Moves1_sound : wpVTrace wb12State0 wb12Moves1 = some (wpVGoal 12) := by
  decide +kernel

theorem wb12Solvable : pileSolvable 12 (winklerBound 12) := by
  have h0 : wpVTrace (wpVStart 12) (wb12Moves0 ++ (wb12Moves1)) = some (wpVGoal 12) :=
    wpVAppend (wpVStart 12) wb12State0 (wpVGoal 12) wb12Moves0 (wb12Moves1) wb12Moves0_sound wb12Moves1_sound
  have hn : (wb12Moves0 ++ (wb12Moves1)).length = winklerBound 12 := by decide +kernel
  rw [← hn]
  exact wpVSolvable (wb12Moves0 ++ (wb12Moves1)) h0
