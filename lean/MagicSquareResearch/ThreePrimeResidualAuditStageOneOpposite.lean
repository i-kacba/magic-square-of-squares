import MagicSquareResearch.ThreePrimeResidualAuditStageOne

/-! Block comparisons implied by strict corner or edge height bounds. -/
namespace ThreePrimeResidual.AuditStageOne

/-- A corner-exceptional block is smaller than its complement, by the
strict fourth-power improvement in the corner quotient. -/
theorem corner_opposite {s M : ℤ} {k : ℕ} (s2 : 2 ≤ s) (m0 : 0 ≤ M)
    (height : s^(4*k+8) < 4*(M^2)^2) : s^k < M := by
  by_contra! large
  have cmp := pow_le_pow_left₀ m0 large 4
  have nm : (M^2)^2 ≤ s^(4*k) := by
    simpa only [←pow_mul,Nat.reduceMul,Nat.mul_comm k 4] using cmp
  have strict := height.trans_le (mul_le_mul_of_nonneg_left nm (by norm_num))
  rw [pow_add,mul_comm (4:ℤ)] at strict
  have low := lt_of_mul_lt_mul_left strict (by positivity)
  have impossible := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2) s2 8
  norm_num at impossible
  omega

/-- For an exponent-one edge, the residual norm is at most the squared
complement. The edge height excludes a dominant prime block. -/
theorem edge_one_opposite {s M N : ℤ} (s2 : 2 ≤ s) (m0 : 0 ≤ M)
    (content : N ≤ M^2) (height : s^4 < 2*N) : s < M := by
  by_contra! large
  have cmp := pow_le_pow_left₀ m0 large 2
  have strict := height.trans_le (mul_le_mul_of_nonneg_left (content.trans cmp) (by norm_num))
  have C : s^2*s^2 < 2*s^2 := by nlinarith only [strict]
  have low := lt_of_mul_lt_mul_right C (sq_nonneg s)
  have impossible := mul_self_le_mul_self (by decide : (0:ℤ) ≤ 2) s2
  nlinarith only [low,impossible]

/-- At exponent two, aligned content at least two makes the edge height
strictly stronger than the comparison with the complement. -/
theorem edge_two_opposite {s M N : ℤ} (m0 : 0 ≤ M)
    (content : 2*N ≤ M^2) (height : s^4 < 2*N) : s^2 < M := by
  have C : (s^2)^2 < M^2 := by nlinarith only [height.trans_le content]
  exact (sq_lt_sq₀ (sq_nonneg s) m0).mp C

#print axioms corner_opposite
#print axioms edge_one_opposite
#print axioms edge_two_opposite
end ThreePrimeResidual.AuditStageOne
