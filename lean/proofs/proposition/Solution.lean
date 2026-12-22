import Target
import LowerBound
import Case2
import Case3
import Case4
import Case5
import Case7
import Case8
import Case9
import Case10
import Case11
import Case12
import Case13
import Case14
import Case15
import Case16
import Case17
import Case18
import Case19
import Case20
import Case21
import Case22
import Case23
import Case25
import Case27

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  have hsize : 2 ≤ n := by rcases hn with h | h | h <;> omega
  have hsol : pileSolvable n (winklerBound n) := by
    rcases hn with h | rfl | rfl
    · have h₁ := h.1
      have h₂ := h.2.1
      have h₃ := h.2.2
      interval_cases n
      · exact wb2Solvable
      · exact wb3Solvable
      · exact wb4Solvable
      · exact wb5Solvable
      · exact (h₃ rfl).elim
      · exact wb7Solvable
      · exact wb8Solvable
      · exact wb9Solvable
      · exact wb10Solvable
      · exact wb11Solvable
      · exact wb12Solvable
      · exact wb13Solvable
      · exact wb14Solvable
      · exact wb15Solvable
      · exact wb16Solvable
      · exact wb17Solvable
      · exact wb18Solvable
      · exact wb19Solvable
      · exact wb20Solvable
      · exact wb21Solvable
      · exact wb22Solvable
      · exact wb23Solvable
    · exact wb25Solvable
    · exact wb27Solvable
  change sInf {k : ℕ | pileSolvable n k} = winklerBound n
  apply le_antisymm (Nat.sInf_le hsol)
  exact wbLowerBound n hsize _ (Nat.sInf_mem (s := {k : ℕ | pileSolvable n k}) ⟨_, hsol⟩)
