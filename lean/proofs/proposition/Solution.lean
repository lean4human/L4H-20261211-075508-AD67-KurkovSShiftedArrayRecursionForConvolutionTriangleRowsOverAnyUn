import Target

open PowerSeries

private theorem tailSplit {K : Type} [Semiring K] (a : ℕ → K) (k : ℕ) :
    kurkovB a k = C (a k) + X * kurkovB a (k + 1) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    simp [kurkovB]
  | succ n =>
    simp [kurkovB, coeff_succ_X_mul, Nat.add_assoc, Nat.add_comm 1 n]

private theorem seriesShift {K : Type} [Semiring K] (a : ℕ → K) :
    kurkovA a = X * kurkovB a 1 := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    simp [kurkovA, coeff_zero_X_mul]
  | succ n =>
    simp [kurkovA, kurkovB, coeff_succ_X_mul, Nat.add_comm 1 n]

private theorem powTailShift {K : Type} [Semiring K] (a : ℕ → K) (r : ℕ)
    (F : PowerSeries K) :
    kurkovA a ^ (r + 1) * F = (kurkovA a ^ r * kurkovB a 1 * F) * X := by
  calc
    _ = kurkovA a ^ r * (X * kurkovB a 1) * F := by
      rw [pow_succ, ← seriesShift]
    _ = (kurkovA a ^ r * kurkovB a 1 * F) * X := by
      rw [X_mul (φ := kurkovB a 1), ← mul_assoc]
      rw [mul_assoc (kurkovA a ^ r * kurkovB a 1) X F, X_mul (φ := F), ← mul_assoc]

private theorem powTailCoeffZero {K : Type} [Semiring K] (a : ℕ → K)
    (n r : ℕ) (h : n < r) (F : PowerSeries K) : coeff n (kurkovA a ^ r * F) = 0 := by
  induction n generalizing r F with
  | zero =>
    cases r with
    | zero => omega
    | succ r => rw [powTailShift, coeff_zero_mul_X]
  | succ n ih =>
    cases r with
    | zero => omega
    | succ r =>
      rw [powTailShift, coeff_succ_mul_X]
      simpa only [mul_assoc] using ih r (by omega) (kurkovB a 1 * F)

private theorem coeffTailStep {K : Type} [Semiring K] (a : ℕ → K) (n r k : ℕ) :
    coeff (n + 1) (kurkovA a ^ r * kurkovB a k) =
      coeff (n + 1) (kurkovA a ^ r) * a k +
      coeff n (kurkovA a ^ r * kurkovB a (k + 1)) := by
  conv_lhs => rw [tailSplit a k]
  rw [mul_add, map_add, coeff_mul_C, X_mul (φ := kurkovB a (k + 1)), ← mul_assoc,
    coeff_succ_mul_X]

private theorem coeffPowStep {K : Type} [Semiring K] (a : ℕ → K) (n r : ℕ) :
    coeff (n + 1) (kurkovA a ^ (r + 1)) =
      coeff n (kurkovA a ^ r * kurkovB a 1) := by
  have h := powTailShift a r 1
  simp only [mul_one] at h
  rw [h, coeff_succ_mul_X]

private noncomputable def tailSum {K : Type} [Semiring K] (a : ℕ → K) (n k : ℕ) :
    Polynomial K :=
  ∑ r ∈ Finset.range (n + 1), Polynomial.X ^ r *
    Polynomial.C (coeff n (kurkovA a ^ r * kurkovB a k))

private theorem rowStep {K : Type} [Semiring K] (a : ℕ → K) (n : ℕ) :
    (∑ r ∈ Finset.range (n + 2),
      Polynomial.X ^ r * Polynomial.C (coeff (n + 1) (kurkovA a ^ r))) =
      Polynomial.X * tailSum a n 1 := by
  rw [Finset.sum_range_succ', tailSum, Finset.mul_sum]
  rw [pow_zero, pow_zero, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n),
    Polynomial.C_0, mul_zero, add_zero]
  apply Finset.sum_congr rfl
  intro r _
  rw [coeffPowStep, pow_succ', mul_assoc]

private theorem tailStep {K : Type} [Semiring K] (a : ℕ → K) (n k : ℕ) :
    tailSum a (n + 1) k =
      tailSum a n (k + 1) + Polynomial.X * tailSum a n 1 * Polynomial.C (a k) := by
  unfold tailSum at ⊢
  simp_rw [coeffTailStep, map_add, Polynomial.C_mul, mul_add, ← mul_assoc]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  have htrim :
      (∑ r ∈ Finset.range (n + 1 + 1),
        Polynomial.X ^ r * Polynomial.C (coeff n (kurkovA a ^ r * kurkovB a (k + 1)))) =
      ∑ r ∈ Finset.range (n + 1),
        Polynomial.X ^ r * Polynomial.C (coeff n (kurkovA a ^ r * kurkovB a (k + 1))) := by
    rw [Finset.sum_range_succ, powTailCoeffZero a n (n + 1) (Nat.lt_succ_self n),
      Polynomial.C_0, mul_zero, add_zero]
  rw [htrim, rowStep]
  exact add_comm _ _

private theorem tailFormula {K : Type} [Semiring K] (a : ℕ → K) (n k : ℕ) :
    kurkovR a (n + 1) k = tailSum a n k := by
  induction n generalizing k with
  | zero =>
    simp [kurkovR, tailSum, kurkovB]
  | succ n ih =>
    rw [kurkovR, ih (k + 1), ih 1, tailStep]

theorem wishpool_solution : wishpool_target_prop := by
  intro K _ a
  constructor
  · intro n k hn _
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simpa only [Nat.add_sub_cancel, tailSum] using tailFormula a m k
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [tailFormula]
    unfold kurkovP kurkovT
    simp_rw [← Polynomial.X_pow_mul_C]
    exact rowStep a m
