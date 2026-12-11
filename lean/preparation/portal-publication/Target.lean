import Mathlib

-- note.tex eq. (rows): A(z) = ∑_{j≥1} a_j z^j (the value `a 0` is never used).
noncomputable def kurkovA {K : Type} [Semiring K] (a : ℕ → K) : PowerSeries K :=
  PowerSeries.mk fun j => if j = 0 then 0 else a j

-- note.tex eq. (tailformula): B_k(z) = ∑_{j≥0} a_{k+j} z^j.
noncomputable def kurkovB {K : Type} [Semiring K] (a : ℕ → K) (k : ℕ) : PowerSeries K :=
  PowerSeries.mk fun j => a (k + j)

-- note.tex eq. (rows): T(n,r) = [z^n] A(z)^r.
noncomputable def kurkovT {K : Type} [Semiring K] (a : ℕ → K) (n r : ℕ) : K :=
  PowerSeries.coeff n (kurkovA a ^ r)

-- note.tex eq. (rows): P_n(x) = ∑_{r=0}^n T(n,r) x^r.
noncomputable def kurkovP {K : Type} [Semiring K] (a : ℕ → K) (n : ℕ) : Polynomial K :=
  ∑ r ∈ Finset.range (n + 1), Polynomial.C (kurkovT a n r) * Polynomial.X ^ r

-- note.tex eq. (recursion): R(1,k) = a_k, R(n,k) = R(n-1,k+1) + x R(n-1,1) a_k (n>1).
-- Only n ≥ 1 is meaningful; the value at n = 0 is an unused junk value.
noncomputable def kurkovR {K : Type} [Semiring K] (a : ℕ → K) : ℕ → ℕ → Polynomial K
  | 0, _ => 0
  | 1, k => Polynomial.C (a k)
  | (n + 2), k =>
      kurkovR a (n + 1) (k + 1) + Polynomial.X * kurkovR a (n + 1) 1 * Polynomial.C (a k)

def wishpool_target_prop : Prop :=
  ∀ (K : Type) [Semiring K] (a : ℕ → K),
    (∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      kurkovR a n k =
        ∑ r ∈ Finset.range n,
          Polynomial.X ^ r *
            Polynomial.C (PowerSeries.coeff (n - 1) (kurkovA a ^ r * kurkovB a k))) ∧
    (∀ n : ℕ, 1 ≤ n → kurkovP a n = Polynomial.X * kurkovR a n 1)
