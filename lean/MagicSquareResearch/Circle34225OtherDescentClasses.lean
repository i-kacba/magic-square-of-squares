import MagicSquareResearch.Circle34225OtherClassOne
import MagicSquareResearch.Circle34225OtherClassTwo

/-! Local squareclass elimination on one secondary elliptic curve. -/
namespace Circle34225Other.Descent
open MagicSquareCircle289Twist (products)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private theorem rowsfalse {k j l : ℕ} (r : IntegralRow false k j l)
    (K : k∈products (psK false)) (J : j∈products (psJ false)) (L : l∈products (psL false))
    (eq : l=third k j) : goalRow false k j l=true := by
  have E : ∀ t∈candidates, check 233 false t.1 t.2.1 t.2.2=true → check 289 false t.1 t.2.1 t.2.2=true →
    check 1369 false t.1 t.2.1 t.2.2=true → goalRow false t.1 t.2.1 t.2.2=true := by decide +kernel
  exact E (k,j,l) (prelim r K J L eq)
    (small_sieve (p:=233) (e:=1) (by decide) (by decide) r)
    (small_sieve (p:=17) (e:=2) (by decide) (by decide) r)
    (small_sieve (p:=37) (e:=2) (by decide) (by decide) r)

theorem classes {d : Bool} {x y : ℚ} (h : Upper d x) (c : Curve d x y) :
    Classes d x 1 1 1 ∨ Classes d x (classes3 d).1 (classes3 d).2.1 (classes3 d).2.2 := by
  obtain ⟨k,j,l,ks,js,ls,kd,jd,ld,sq,r,p,q,t,hp,hq,ht⟩ := upper_coordinates h c
  have K : k∈products (psK d) := member ks kd (by cases d <;> decide +kernel) (by cases d <;> decide +kernel)
  have J : j∈products (psJ d) := member js jd (by cases d <;> decide +kernel) (by cases d <;> decide +kernel)
  have L : l∈products (psL d) := member ls ld (by cases d <;> decide +kernel) (by cases d <;> decide +kernel)
  have eq := third_eq ks js ls sq
  have row : goalRow d k j l=true := by
    cases d
    · exact rowsfalse r K J L eq
    · exact rowstrue r K J L eq
  simp only [goalRow,Bool.or_eq_true,beq_iff_eq,Prod.mk.injEq] at row
  have tail : (k,j,l)=classes3 d → k=(classes3 d).1 ∧ j=(classes3 d).2.1 ∧ l=(classes3 d).2.2 := by rintro H; exact ⟨congrArg Prod.fst H,congrArg (fun t => t.2.1) H,congrArg (fun t => t.2.2) H⟩
  rcases row with ⟨rfl,rfl,rfl⟩|H
  · exact Or.inl ⟨p,q,t,hp,hq,ht⟩
  · obtain ⟨hk,hj,hl⟩ := tail H
    exact Or.inr ⟨p,q,t,hk ▸ hp,hj ▸ hq,hl ▸ ht⟩

end Circle34225Other.Descent
