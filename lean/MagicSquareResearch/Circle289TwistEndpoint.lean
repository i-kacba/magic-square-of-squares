import MagicSquareResearch.Circle289TwistDyadic
import MagicSquareResearch.Circle289TwistTranslate
import MagicSquareResearch.Circle289TwistNeg1Classes
import MagicSquareResearch.Circle289Twist119Classes
import MagicSquareResearch.Circle289Twist161Classes
import MagicSquareResearch.Circle289TwistNeg391Classes

/-! Complete arithmetic descent on the four twists of the 289 fiber. -/
namespace MagicSquareCircle289Twist

theorem upper_classes : UpperClasses := by
  intro d u y hd hu hy
  rcases hd with H|H|H|H <;> subst d
  · obtain ⟨k,j,l,ks,js,ls,kd,jd,ld,sq,row,p,q,r,hp,hq,hr⟩ := upper_coordinates (D:= -1) hu hy
    have cls := DNeg1.rows (DNeg1.memK ks kd) (DNeg1.memJ js jd) (DNeg1.memL ls ld) sq row
    rcases cls with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · left; exact ⟨p,q,r,hp,hq,hr⟩
    · have C : Classes (-1) u 34 2 17 := ⟨p,q,r,hp,hq,hr⟩
      exact Or.inr (Or.inr (Or.inr ⟨rfl,C⟩))
  · obtain ⟨k,j,l,ks,js,ls,kd,jd,ld,sq,row,p,q,r,hp,hq,hr⟩ := upper_coordinates (D:= 119) hu hy
    have cls := D119.rows (D119.memK ks kd) (D119.memJ js jd) (D119.memL ls ld) sq row
    rcases cls with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · left; exact ⟨p,q,r,hp,hq,hr⟩
    · have C : Classes (119) u 119 119 1 := ⟨p,q,r,hp,hq,hr⟩
      exact Or.inr (Or.inl ⟨Or.inl rfl,C⟩)
  · obtain ⟨k,j,l,ks,js,ls,kd,jd,ld,sq,row,p,q,r,hp,hq,hr⟩ := upper_coordinates (D:= 161) hu hy
    have cls := D161.rows (D161.memK ks kd) (D161.memJ js jd) (D161.memL ls ld) sq row
    rcases cls with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · left; exact ⟨p,q,r,hp,hq,hr⟩
    · have C : Classes (161) u 161 161 1 := ⟨p,q,r,hp,hq,hr⟩
      exact Or.inr (Or.inl ⟨Or.inr rfl,C⟩)
  · obtain ⟨k,j,l,ks,js,ls,kd,jd,ld,sq,row,p,q,r,hp,hq,hr⟩ := upper_coordinates (D:= -391) hu hy
    have cls := DNeg391.rows (DNeg391.memK ks kd) (DNeg391.memJ js jd) (DNeg391.memL ls ld) sq row
    rcases cls with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · left; exact ⟨p,q,r,hp,hq,hr⟩
    · have C : Classes (-391) u 1 391 391 := ⟨p,q,r,hp,hq,hr⟩
      exact Or.inr (Or.inr (Or.inl ⟨rfl,C⟩))

theorem no_split {d : ℚ} (hd : Allowed d) (x : ℚ) : ¬ Split d x :=
  no_split_of_predecessor hd (fun _ hx => predecessor_of_classes upper_classes hd hx) x

end MagicSquareCircle289Twist

namespace MagicSquareCircle289Individual
open MagicSquareCoupled

theorem twist_points : TwistPoints :=
  MagicSquareCircle289Twist.twist_points_of_no_split (fun _ x hd => MagicSquareCircle289Twist.no_split hd x)

theorem individual_locus {z w : ℚ} (circle : z^2+w^2=1) :
    corners (240*w/289) ↔ z=0 ∨ w=0 := individual_locus_of_descent twist_points circle

theorem full_lifts {z w : ℚ} (circle : z^2+w^2=1) :
    (corners (161*z/289) ∧ corners (240*w/289)) ↔ z=0 ∧ (w=1 ∨ w= -1) :=
  full_lifts_of_descent twist_points circle

#print axioms twist_points
#print axioms individual_locus
#print axioms full_lifts

end MagicSquareCircle289Individual
