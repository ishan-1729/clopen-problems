import Numeric
import KtMinor45.SmallData.S004
import KtMinor45.SmallData.S012
import KtMinor45.SmallData.S020
import KtMinor45.SmallData.S028
import KtMinor45.SmallData.S036
import KtMinor45.SmallData.S044

namespace KtMinor45
open Hadwiger

private theorem finite_data (h : ℕ) (h3 : 3 ≤ h) (h50 : h < 50) :
    ∃ cs, smallOK (h+1) (threshold h) cs = true := by
  interval_cases h
  · exact ⟨certs4,small4⟩
  · exact ⟨certs5,small5⟩
  · exact ⟨certs6,small6⟩
  · exact ⟨certs7,small7⟩
  · exact ⟨certs8,small8⟩
  · exact ⟨certs9,small9⟩
  · exact ⟨certs10,small10⟩
  · exact ⟨certs11,small11⟩
  · exact ⟨certs12,small12⟩
  · exact ⟨certs13,small13⟩
  · exact ⟨certs14,small14⟩
  · exact ⟨certs15,small15⟩
  · exact ⟨certs16,small16⟩
  · exact ⟨certs17,small17⟩
  · exact ⟨certs18,small18⟩
  · exact ⟨certs19,small19⟩
  · exact ⟨certs20,small20⟩
  · exact ⟨certs21,small21⟩
  · exact ⟨certs22,small22⟩
  · exact ⟨certs23,small23⟩
  · exact ⟨certs24,small24⟩
  · exact ⟨certs25,small25⟩
  · exact ⟨certs26,small26⟩
  · exact ⟨certs27,small27⟩
  · exact ⟨certs28,small28⟩
  · exact ⟨certs29,small29⟩
  · exact ⟨certs30,small30⟩
  · exact ⟨certs31,small31⟩
  · exact ⟨certs32,small32⟩
  · exact ⟨certs33,small33⟩
  · exact ⟨certs34,small34⟩
  · exact ⟨certs35,small35⟩
  · exact ⟨certs36,small36⟩
  · exact ⟨certs37,small37⟩
  · exact ⟨certs38,small38⟩
  · exact ⟨certs39,small39⟩
  · exact ⟨certs40,small40⟩
  · exact ⟨certs41,small41⟩
  · exact ⟨certs42,small42⟩
  · exact ⟨certs43,small43⟩
  · exact ⟨certs44,small44⟩
  · exact ⟨certs45,small45⟩
  · exact ⟨certs46,small46⟩
  · exact ⟨certs47,small47⟩
  · exact ⟨certs48,small48⟩
  · exact ⟨certs49,small49⟩
  · exact ⟨certs50,small50⟩

theorem finite_minor {X : Type*} [Fintype X] (G : SimpleGraph X) (h : ℕ) (h3 : 3 ≤ h)
    (h50 : h < 50) (hd : (threshold h : ℝ) ≤ density G) : HasKMinor G (h+1) := by
  obtain ⟨cs,hc⟩ := finite_data h h3 h50
  exact smallOK_sound (h+1) (threshold h) cs hc G hd

end KtMinor45
