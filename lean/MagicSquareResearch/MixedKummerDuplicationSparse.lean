import MagicSquareResearch.MixedMordellWeilCoordinates

/-! A sparse integer polynomial identity checker for the homogeneous Bézout identities. -/
namespace MagicSquareCenter.MixedKummerDuplication
namespace Sparse

structure Power where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
deriving DecidableEq

structure Term where
  power : Power
  coefficient : ℤ
deriving DecidableEq

abbrev Poly := List Term

def mon {R : Type*} [CommRing R] (p : Power) (v : Fin 4 → R) : R :=
  v 0^p.a*v 1^p.b*v 2^p.c*v 3^p.d

def value {R : Type*} [CommRing R] (v : Fin 4 → R) (t : Term) := (t.coefficient:R)*mon t.power v

def eval {R : Type*} [CommRing R] (v : Fin 4 → R) (s : Poly) := (s.map (value v)).sum

def multiplyTerm (x y : Term) : Term :=
  ⟨⟨x.power.a+y.power.a,x.power.b+y.power.b,x.power.c+y.power.c,x.power.d+y.power.d⟩,
    x.coefficient*y.coefficient⟩

def mul (s t : Poly) : Poly := s.flatMap fun a => t.map (multiplyTerm a)

def key (x : Term) := ((x.power.a*16+x.power.b)*16+x.power.c)*16+x.power.d
def mergeHead (t : Term) (s : Poly) : Poly :=
  match s with
  | [] => if t.coefficient=0 then [] else [t]
  | x::xs => if t.power=x.power then
      if t.coefficient+x.coefficient=0 then xs else ⟨x.power,t.coefficient+x.coefficient⟩::xs
    else t::x::xs

/-- Split by a fixed number of bits of the exponent key. The proof of
soundness also covers key collisions, which can only cause a failed check. -/
def radix : ℕ → Poly → Bool
  | 0, s => (s.foldr mergeHead []).isEmpty
  | n+1, s => if s.isEmpty then true else
      radix n (s.filter (fun t => (key t).testBit n)) &&
      radix n (s.filter (fun t => !((key t).testBit n)))

def zeroTest (s : Poly) := radix 16 s

variable {R : Type*} [CommRing R] (v : Fin 4 → R)

@[simp] theorem eval_cons (t : Term) (s : Poly) : eval v (t::s)=value v t+eval v s := by simp [eval]
@[simp] theorem eval_nil : eval v []=0 := rfl
@[simp] theorem eval_append (s t : Poly) : eval v (s++t)=eval v s+eval v t := by simp [eval]
theorem eval_mul (s t : Poly) : eval v (mul s t)=eval v s*eval v t := by
  have product (x y : Term) : value v (multiplyTerm x y)=value v x*value v y := by
    simp [value,multiplyTerm,mon,pow_add]; ring
  have oneTerm (x : Term) : eval v (t.map (multiplyTerm x))=value v x*eval v t := by
    induction t with
    | nil => simp
    | cons h t ih => simp [product,ih,mul_add]
  induction s with
  | nil => simp [mul]
  | cons h s ih =>
    rw [show mul (h::s) t=t.map (multiplyTerm h)++mul s t from rfl,eval_append,oneTerm,ih,eval_cons,add_mul]

private theorem eval_merge (t : Term) (s : Poly) : eval v (mergeHead t s)=value v t+eval v s := by
  cases s with
  | nil => by_cases h : t.coefficient=0 <;> simp [mergeHead,h,value]
  | cons x s =>
    by_cases h : t.power=x.power
    · by_cases z : t.coefficient+x.coefficient=0
      · have Z : (t.coefficient:R)+(x.coefficient:R)=0 := by rw [← Int.cast_add,z,Int.cast_zero]
        simp only [mergeHead,h,if_true,z,eval_cons,value]
        linear_combination -(mon x.power v)*Z
      · simp [mergeHead,h,z,value,add_mul,add_assoc]
    · simp [mergeHead,h]

private theorem eval_split (s : Poly) (f : Term → Bool) :
    eval v (s.filter f)+eval v (s.filter (fun t => !(f t)))=eval v s := by
  induction s with
  | nil => simp
  | cons h t ih =>
    cases V : f h <;> simp [List.filter_cons,V] <;> linear_combination ih

theorem sound (s : Poly) (h : zeroTest s=true) : eval v s=0 := by
  have folded (q : Poly) : eval v (q.foldr mergeHead [])=eval v q := by
    induction q with
    | nil => rfl
    | cons t q ih => rw [List.foldr_cons,eval_merge,ih,eval_cons]
  suffices H : ∀ (n : ℕ) (q : Poly), radix n q=true → eval v q=0 from H 16 s h
  intro n
  induction n with
  | zero =>
    intro q hq
    have z : q.foldr mergeHead []=[] := List.isEmpty_iff.mp hq
    rw [←folded,z,eval_nil]
  | succ n ih =>
    intro q hq
    cases q with
    | nil => rfl
    | cons t ts =>
      have W : radix n ((t::ts).filter (fun x => (key x).testBit n))=true ∧
          radix n ((t::ts).filter (fun x => !((key x).testBit n)))=true := by
        simpa only [radix,List.isEmpty_cons,Bool.false_eq_true,if_false,Bool.and_eq_true] using hq
      rw [←eval_split v (t::ts) (fun x => (key x).testBit n),ih _ W.1,ih _ W.2,add_zero]

end Sparse
end MagicSquareCenter.MixedKummerDuplication
