import MagicSquareResearch.SmoothOffset

/-! The integer classification for opposite-parity half-angle parameters. -/

namespace MagicSquareSmoothOffset

/-- All prime divisors are in the set \(\{2,3,5\}\). -/
def Smooth235 (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p=2 ∨ p=3 ∨ p=5

private theorem distinct_prime_divisors {a b p q : ℕ} (co : a.Coprime b)
    (pp : p.Prime) (pa : p∣a) (qb : q∣b) : p≠q := by
  rintro rfl
  exact pp.not_dvd_one (co.gcd_eq_one ▸ Nat.dvd_gcd pa qb)

private theorem even_smooth_power {a b : ℕ} (ap : 0<a) (sa : Smooth235 a)
    (co : a.Coprime b) (b3 : 3∣b) (b5 : 5∣b) : ∃ k : ℕ, a=2^k := by
  refine ⟨a.primeFactorsList.length, Nat.eq_prime_pow_of_unique_prime_dvd ap.ne' ?_⟩
  intro p pp pa
  rcases sa p pp pa with rfl|rfl|rfl
  · rfl
  · exact (distinct_prime_divisors co pp pa b3 rfl).elim
  · exact (distinct_prime_divisors co pp pa b5 rfl).elim

private theorem even_eq_two_pow {a : ℕ} (sa : Smooth235 a)
    {b c : ℕ} (hb : 1<b) (hc : 1<c) (ob : Odd b) (oc : Odd c)
    (sb : Smooth235 b) (sc : Smooth235 c)
    (ab : a.Coprime b) (ac : a.Coprime c) (bc : b.Coprime c) (ap : 0<a) :
    ∃ k : ℕ, a=2^k := by
  obtain ⟨p,pp,pb⟩ := Nat.exists_prime_and_dvd (ne_of_gt hb)
  obtain ⟨q,qp,qc⟩ := Nat.exists_prime_and_dvd (ne_of_gt hc)
  have bd := (sb p pp pb).resolve_left (fun h => ob.not_two_dvd_nat (h ▸ pb))
  have cd := (sc q qp qc).resolve_left (fun h => oc.not_two_dvd_nat (h ▸ qc))
  have ne := distinct_prime_divisors bc pp pb qc
  rcases bd with rfl|rfl <;> rcases cd with rfl|rfl
  · exact (ne rfl).elim
  · exact even_smooth_power ap sa (ab.mul_right ac)
      (dvd_mul_of_dvd_left pb _) (dvd_mul_of_dvd_right qc _)
  · exact even_smooth_power ap sa (ab.mul_right ac)
      (dvd_mul_of_dvd_right qc _) (dvd_mul_of_dvd_left pb _)
  · exact (ne rfl).elim

private theorem odd_component_power {a b : ℕ} (a0 : 0<a) (b1 : 1<b)
    (oa : Odd a) (ob : Odd b) (sa : Smooth235 a) (sb : Smooth235 b) (co : a.Coprime b) :
    ∃ p k : ℕ, (p=3 ∨ p=5) ∧ a=p^k := by
  obtain ⟨q,qp,qb⟩ := Nat.exists_prime_and_dvd (ne_of_gt b1)
  have q35 := (sb q qp qb).resolve_left (fun h => ob.not_two_dvd_nat (h ▸ qb))
  have no (p : ℕ) (pp : p.Prime) (pa : p∣a) : p≠2 ∧ p≠q :=
    ⟨fun h => oa.not_two_dvd_nat (h ▸ pa), distinct_prime_divisors co pp pa qb⟩
  rcases q35 with rfl|rfl
  · refine ⟨5,a.primeFactorsList.length,Or.inr rfl,Nat.eq_prime_pow_of_unique_prime_dvd a0.ne' ?_⟩
    intro p pp pa
    have H := no p pp pa
    exact ((sa p pp pa).resolve_left H.1).resolve_left H.2
  · refine ⟨3,a.primeFactorsList.length,Or.inl rfl,Nat.eq_prime_pow_of_unique_prime_dvd a0.ne' ?_⟩
    intro p pp pa
    have H := no p pp pa
    exact ((sa p pp pa).resolve_left H.1).resolve_right H.2

private theorem odd_prime_pow_mod_eight {p k : ℕ} (hp : p=3 ∨ p=5) :
    p^k%8 = if k%2=0 then 1 else p := by
  have sq : p^2%8=1 := by rcases hp with rfl|rfl <;> decide
  have base : p%8=p := by rcases hp with rfl|rfl <;> decide
  have even (r : ℕ) : (p^2)^r%8=1 := by
    rw [Nat.pow_mod (p^2),sq]
    simp
  by_cases hk : k%2=0
  · rw [if_pos hk,show k=2*(k/2) by omega,pow_mul]
    exact even _
  · rw [if_neg hk,show k=2*(k/2)+1 by omega,pow_succ,pow_mul,Nat.mul_mod,even,base]
    simpa using base

private theorem odd_component_mod_eight {a b : ℕ} (a0 : 0<a) (b1 : 1<b)
    (oa : Odd a) (ob : Odd b) (sa : Smooth235 a) (sb : Smooth235 b) (co : a.Coprime b) :
    a%8≠7 := by
  obtain ⟨p,k,hp,e⟩ := odd_component_power a0 b1 oa ob sa sb co
  rw [e,odd_prime_pow_mod_eight hp]
  split <;> omega

private theorem two_pow_mod_eight {k : ℕ} (hk : 3≤k) : 2^k%8=0 :=
  Nat.dvd_iff_mod_eq_zero.mp (pow_dvd_pow 2 hk : (2:ℕ)^3∣2^k)

private theorem odd_dvd_two_pow {a k : ℕ} (oa : Odd a) (ad : a∣2^k) : a=1 := by
  by_contra h
  obtain ⟨p,pp,pa⟩ := Nat.exists_prime_and_dvd h
  have e := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow (pa.trans ad))
  exact oa.not_two_dvd_nat (e ▸ pa)

private theorem square_next_to_two_pow {v k : ℕ} (vo : Odd v) (vb : 1<v)
    (h : v^2=2^k+1) : v=3 := by
  have hv : 1≤v := by omega
  have fac : (v-1)*(v+1)=2^k := by
    have h' : (v:ℤ)^2=(2:ℤ)^k+1 := by exact_mod_cast h
    zify [hv]
    nlinarith only [h']
  have vpar := Nat.odd_iff.mp vo
  let a := (v-1)/2
  have aeq : 2*a=v-1 := by dsimp [a]; omega
  have a1eq : 2*(a+1)=v+1 := by omega
  have d0 : a∣2^k := by
    rw [←fac,←aeq]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have d1 : a+1∣2^k := by
    rw [←fac,←a1eq]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  by_cases ha : a%2=1
  · have one := odd_dvd_two_pow (Nat.odd_iff.mpr ha) d0
    omega
  · have one := odd_dvd_two_pow (Nat.odd_iff.mpr (by omega)) d1
    omega

private theorem at_least_one_unit {m n d s : ℕ} (mn : m.Coprime n)
    (md : m.Coprime d) (ms : m.Coprime s) (nd : n.Coprime d)
    (ns : n.Coprime s) (ds : d.Coprime s) (n1 : 1<n) (s1 : 1<s)
    (sm : Smooth235 m) (sn : Smooth235 n) (sd : Smooth235 d) (ss : Smooth235 s) :
    m=1 ∨ d=1 := by
  by_contra! h
  obtain ⟨p,pp,pm⟩ := Nat.exists_prime_and_dvd h.1
  obtain ⟨q,qp,qn⟩ := Nat.exists_prime_and_dvd (ne_of_gt n1)
  obtain ⟨r,rp,rd⟩ := Nat.exists_prime_and_dvd h.2
  obtain ⟨t,tp,ts⟩ := Nat.exists_prime_and_dvd (ne_of_gt s1)
  have pq := distinct_prime_divisors mn pp pm qn
  have pr := distinct_prime_divisors md pp pm rd
  have pt := distinct_prime_divisors ms pp pm ts
  have qr := distinct_prime_divisors nd qp qn rd
  have qt := distinct_prime_divisors ns qp qn ts
  have rt := distinct_prime_divisors ds rp rd ts
  have card : ({p,q,r,t} : Finset ℕ).card=4 := by
    simp [Finset.card_insert_of_notMem,pq,pr,pt,qr,qt,rt]
  have sub : ({p,q,r,t} : Finset ℕ) ⊆ {2,3,5} := by
    intro x hmem
    simp only [Finset.mem_insert,Finset.mem_singleton] at hmem ⊢
    rcases hmem with rfl|rfl|rfl|rfl
    · exact sm _ pp pm
    · exact sn _ qp qn
    · exact sd _ rp rd
    · exact ss _ tp ts
  have hcard := Finset.card_le_card sub
  rw [card] at hcard
  norm_num at hcard

private theorem consecutive_235 {a b : ℕ} (a1 : 1<a) (b1 : 1<b)
    (ea : a%2=0) (ob : Odd b) (co : a.Coprime b)
    (sa : Smooth235 a) (sb : Smooth235 b) (ss : Smooth235 (a+b))
    (near : b+1=a ∨ a+1=b) :
    (a=2 ∧ b=3) ∨ (a=4 ∧ b=5) := by
  have os : Odd (a+b) := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp ob; omega)
  have ab := Nat.coprime_add_self_right.mpr co
  have ba : b.Coprime (a+b) := Nat.coprime_add_self_right.mpr co.symm
  have ap : 0<a := by omega
  have bp : 0<b := by omega
  have sum1 : 1<a+b := by omega
  obtain ⟨k,ak⟩ := even_eq_two_pow sa
    b1 sum1 ob os sb ss co (by simpa only [Nat.add_comm] using ab) ba ap
  have sum_ne := odd_component_mod_eight (by omega : 0<a+b) b1 os ob ss sb ba.symm
  have klt : k<3 := by
    by_contra! kl
    have az : a%8=0 := ak ▸ two_pow_mod_eight kl
    rcases near with before|after
    · have h7 : (a+b)%8=7 := by omega
      exact sum_ne h7
    · have b1mod : b%8=1 := by omega
      obtain ⟨p,j,pp,bj⟩ := odd_component_power bp sum1 ob os sb ss ba
      have j2 : j%2=0 := by
        by_contra hj
        rw [bj,odd_prime_pow_mod_eight pp,if_neg hj] at b1mod
        omega
      let v := p^(j/2)
      have ve : b=v^2 := by
        rw [bj]
        change p^j=(p^(j/2))^2
        rw [←pow_mul,show j/2*2=j by omega]
      have po : Odd p := by rcases pp with rfl|rfl <;> decide
      have vb : 1<v := by
        by_contra! hv
        interval_cases v <;> norm_num at ve <;> omega
      have vs : v^2=2^k+1 := by rw [←ve,←ak,after]
      have v3 : v=3 := square_next_to_two_pow (show Odd v from po.pow) vb vs
      have b9 : b=9 := by rw [ve,v3]; decide
      have s17 : a+b=17 := by omega
      have h := ss 17 (by decide) (by rw [s17])
      omega
  interval_cases k
  · norm_num at ak
    omega
  · norm_num at ak
    omega
  · norm_num at ak
    have hnot : a+b≠7 := by
      intro sum
      have h := ss 7 (by decide) (by rw [sum])
      omega
    omega

/-- The four reduced parameter pairs with opposite parity. -/
theorem smooth235_parameter_cases {m n : ℕ} (hm : 0<m) (hmn : m<n)
    (co : m.Coprime n) (parity : m%2≠n%2)
    (sm : Smooth235 m) (sn : Smooth235 n) (sd : Smooth235 (n-m)) (ss : Smooth235 (n+m)) :
    (m=1 ∧ n=2) ∨ (m=1 ∧ n=4) ∨ (m=2 ∧ n=3) ∨ (m=4 ∧ n=5) := by
  have od : Odd (n-m) := Nat.odd_iff.mpr (by omega)
  have os : Odd (n+m) := Nat.odd_iff.mpr (by omega)
  have md := (Nat.coprime_sub_self_right hmn.le).mpr co
  have ms := Nat.coprime_add_self_right.mpr co
  have nd := (Nat.coprime_self_sub_right hmn.le).mpr co.symm
  have ns : n.Coprime (n+m) := by
    rw [Nat.add_comm]
    exact Nat.coprime_add_self_right.mpr co.symm
  have ds : (n-m).Coprime (n+m) := by
    have d2 := (Nat.prime_two.coprime_iff_not_dvd.mpr od.not_two_dvd_nat).symm
    rw [show n+m=2*m+(n-m) by omega,Nat.coprime_add_self_right]
    exact d2.mul_right md.symm
  by_cases m1 : m=1
  · subst m
    by_cases n2 : n=2
    · exact Or.inl ⟨rfl,n2⟩
    have nd1 : 1<n-1 := by omega
    obtain ⟨k,nk⟩ := even_eq_two_pow sn
      nd1 (by omega) od os sd ss nd ns ds (by omega)
    have klt : k<3 := by
      by_contra! hk
      have nz : n%8=0 := nk ▸ two_pow_mod_eight hk
      have h7 : (n-1)%8=7 := by omega
      exact odd_component_mod_eight (by omega) (by omega) od os sd ss ds h7
    interval_cases k <;> norm_num at nk <;> omega
  · have gap := (at_least_one_unit co md ms nd ns ds (by omega) (by omega) sm sn sd ss).resolve_left m1
    right; right
    by_cases me : m%2=0
    · exact consecutive_235 (by omega) (by omega) me (Nat.odd_iff.mpr (by omega))
        co sm sn (by simpa only [Nat.add_comm] using ss) (Or.inr (by omega))
    · have c := consecutive_235 (by omega : 1<n) (by omega : 1<m) (by omega)
        (Nat.odd_iff.mpr (by omega)) co.symm sn sm ss (Or.inl (by omega))
      omega

#print axioms smooth235_parameter_cases

end MagicSquareSmoothOffset
