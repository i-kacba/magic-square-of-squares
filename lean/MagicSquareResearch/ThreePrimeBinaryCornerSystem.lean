import MagicSquareResearch.ThreePrimeBinaryCornerCoordinates
import MagicSquareResearch.ThreePrimeBinaryCornerFourth

/-! Elimination of the 111/111 alignments with both full blocks in their physical order. -/
namespace ThreePrimeResidual.Physical.Binary

private theorem mean_left {t k A B X Y p q : ℚ} (P : 0<p) (Q : 0<q) (ne : p≠q)
    (N : A^2+B^2=p^4) (M : X^2+Y^2=q^4) (tn : t≠0) (K : k^2=1+t^2)
    (h1 : t*A+Y=0) (h2 : (1+t^2)*B+(3-t^2)*Y=0)
    (h3 : t*(1+t^2)*X+(1-3*t^2)*Y=0) : False := by
  have nn : 1+t^2≠0 := by positivity
  have A' : A= -Y/t := (eq_div_iff tn).mpr (by linear_combination h1)
  have B' : B=(t^2-3)*Y/(1+t^2) := (eq_div_iff nn).mpr (by linear_combination h2)
  have X' : X=(3*t^2-1)*Y/(t*(1+t^2)) := (eq_div_iff (mul_ne_zero tn nn)).mpr (by linear_combination h3)
  apply fourth_mean (z:=Y*k/t) P Q ne
  rw [←N,←M,A',B',X']
  simp only [div_pow,mul_pow,K]
  field_simp <;> ring

private theorem mean_right {t k A B X Y p q : ℚ} (P : 0<p) (Q : 0<q) (ne : p≠q)
    (N : A^2+B^2=p^4) (M : X^2+Y^2=q^4) (K : k^2=1+t^2)
    (h1 : (1+t^2)*A+(3*t^2-1)*X=0) (h2 : B+t*X=0)
    (h3 : (1+t^2)*Y+t*(t^2-3)*X=0) : False := by
  have nn : 1+t^2≠0 := by positivity
  have A' : A=(1-3*t^2)*X/(1+t^2) := (eq_div_iff nn).mpr (by linear_combination h1)
  have B' : B= -t*X := by linear_combination h2
  have Y' : Y= -t*(t^2-3)*X/(1+t^2) := (eq_div_iff nn).mpr (by linear_combination h3)
  apply fourth_mean (z:=X*k) P Q ne
  rw [←N,←M,A',B',Y']
  simp only [div_pow,mul_pow,K]
  field_simp <;> ring

private theorem positive {p q t k A B X Y b c d : ℚ} (P : 0<p) (Q : 0<q) (ne : p≠q) (bn : B≠0)
    (N : A^2+B^2=p^4) (M : X^2+Y^2=q^4) (tn : t≠0) (K : k^2=1+t^2)
    (sb : b=1 ∨ b= -1) (sc : c=1 ∨ c= -1) (sd : d=1 ∨ d= -1)
    (H : CornerSystem 1 b c d t A B X Y) : False := by
  have D₄ : 4*t≠0 := mul_ne_zero (by norm_num) tn
  have D₁₆ : 16*t≠0 := mul_ne_zero (by norm_num) tn
  have I : t^2+1≠0 := by positivity
  rcases H with ⟨L₁,L₂,L₃,L₄⟩
  rcases sb with rfl|rfl <;> rcases sc with rfl|rfl <;> rcases sd with rfl|rfl
  · apply bn
    apply mul_left_cancel₀ D₁₆
    linear_combination (t^2-3)*L₁-4*t*L₂+(3-t^2)*L₃
  · apply mean_left P Q ne N M tn K
    · apply mul_left_cancel₀ D₄
      linear_combination L₁+L₃
    · linear_combination -L₂
    · apply mul_left_cancel₀ D₄
      linear_combination (1-3*t^2)*L₁+(t^2+1)*L₃
  · apply bn
    apply mul_left_cancel₀ D₁₆
    linear_combination -L₁-t*L₂+3*L₃-t*L₄
  · apply bn
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4:ℚ)≠0) I)
    linear_combination t*L₁-L₂-t*L₃+L₄
  · apply bn
    apply mul_left_cancel₀ (mul_ne_zero D₄ I)
    linear_combination 3*L₁+3*t*L₂+L₃+t*L₄
  · apply mean_right P Q ne N M K
    · linear_combination -L₁
    · apply mul_left_cancel₀ D₄
      linear_combination -L₁-L₃
    · apply mul_left_cancel₀ D₄
      linear_combination (-t^2-1)*L₁-4*t*L₂+(-t^2-1)*L₃
  · apply bn
    apply mul_left_cancel₀ (mul_ne_zero D₁₆ I)
    linear_combination 3*(3*t^2-1)*L₁-3*t*(t^2+5)*L₂+(1-3*t^2)*L₃-t*(3*t^2-1)*L₄
  · apply bn
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (16:ℚ)≠0) (pow_ne_zero 3 tn))
    linear_combination (3*t^2-1)*L₁-4*t*L₂+(1-3*t^2)*L₃

theorem corner_system_excluded {p q t k A B X Y a b c d : ℚ} (P : 0<p) (Q : 0<q) (ne : p≠q)
    (bn : B≠0) (N : A^2+B^2=p^4) (M : X^2+Y^2=q^4) (tn : t≠0) (K : k^2=1+t^2)
    (sa : a=1 ∨ a= -1) (sb : b=1 ∨ b= -1) (sc : c=1 ∨ c= -1) (sd : d=1 ∨ d= -1)
    (H : CornerSystem a b c d t A B X Y) : False := by
  rcases sa with rfl|rfl
  · exact positive P Q ne bn N M tn K sb sc sd H
  · apply positive (b:= -b) (c:= -c) (d:= -d) P Q ne bn N M tn K (by rcases sb with rfl|rfl <;> norm_num)
      (by rcases sc with rfl|rfl <;> norm_num) (by rcases sd with rfl|rfl <;> norm_num)
    obtain ⟨h1,h2,h3,h4⟩ := H
    exact ⟨by linear_combination -h1,by linear_combination -h2,by linear_combination -h3,by linear_combination -h4⟩

#print axioms corner_system_excluded
end ThreePrimeResidual.Physical.Binary
