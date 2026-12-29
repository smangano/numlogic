import OELGroupingGuardPrefixes
import SixthWords

namespace Sixth1494
open Guarded1494.Prefix

def shortWords : List (List Int) :=
  [[1,1,1,1], record7, record21, record22, record24, record52]

/-- The function `covers` in `covers/build.py` supplies 66 prefixes for the six short words.
The kernel checks both the initial cover and every layer transition. -/
theorem shortCovers :
    ∀ w ∈ shortWords,
      ∃ rows, initial 8 rows = true ∧ valid w rows = true := by
  intro w hw
  simp only [shortWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨[[2,3], [7], [29], [116]], by decide +kernel⟩
  · exact ⟨[[4,5,6,7], [2,3], [3], [3], [14], [5], [28]], by decide +kernel⟩
  · exact ⟨[[4,5,6,7], [2,3], [3], [7], [29], [11], [6], [29], [116]], by decide +kernel⟩
  · exact ⟨[[4,5,6,7], [2,3], [3], [14], [5], [28]], by decide +kernel⟩
  · exact ⟨[[4,5,6,7], [2,3], [7], [29], [11], [6], [29], [116]], by decide +kernel⟩
  · exact ⟨[[4,5,6,7], [2,3], [14,15], [58,59], [233], [44,95], [53], [236]], by decide +kernel⟩

end Sixth1494
