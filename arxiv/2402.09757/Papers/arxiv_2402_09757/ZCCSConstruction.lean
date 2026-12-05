module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gobinda Ghosh, Sachin Pathak, "Construction
   of CCC and ZCCS Through Additive Characters Over Galois Field", arXiv:2402.09757 (v1),
   https://arxiv.org/abs/2402.09757. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_09757.CCCConstruction

import Mathlib.Data.Nat.Factors
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Construction of Optimal Z-Complementary Code Sets Over Galois Fields

This module formalizes Section 4 (*Constructions of ZCCS*) of Gobinda Ghosh and Sachin Pathak,
*Construction of CCC and ZCCS Through Additive Characters Over Galois Field* (`arXiv:2402.09757v1`),
covering:

1. **Block-modulated ZCCS sequence family (`zccsBlockWeight`, `zccsSeq`, `zccsCode`,
   `zccsCodeSet`)**:
   - Extending the $(p^r, p^r, p^r)$-CCC sequences $S_{k,l}(i)$ via mixed-radix prime products
     $n = \prod_{m = 0}^{L - 1} p_m$ and phase weights
     $G^{\mathbf{c}}_{k,l}(i') = S_{k,l}(i) \prod_{m = 0}^{L - 1} \omega_{p_m}^{c_m i_m}$, realized
     directly through `InformationTheory.blockModSeq` and `InformationTheory.mixedRadixDigit`.
2. **Correlation factorization and repaired Theorem 2 (`codeSetACCS_zccsCode_of_pos_lt`,
   `codeSetACCS_zccsCode_zero`, `theorem2_zccs`, `theorem2_optimal_zccs`,
   `theorem2_exists_optimal_zccs`, `theorem2_exists_optimal_zccs_of_pos`)**:
   - Proving the sub-block ACCS decomposition (`main.tex:326-329`), zero-shift orthogonality
     (`main.tex:341-359`), and optimality as an $(nq, q, nq, q)$-ZCCS (`IsOptimalZCCS`) with
     sequence length $l = nq$ and ZCZ width $z = q$, together with existence for arbitrary
     $n \ge 1$.
3. **Repaired Example 2 and Erratum 2 disproofs (`example2CodeSet`, `example2_optimal_zccs`,
   `example2_boundary_autocorr`, `erratum_theorem2_impossible`, `erratum_example2_impossible`)**:
   - Instantiating $p = 3, r = 2, p_1 = 2$ on `Example1Field` to obtain an optimal
     $(18, 9, 18, 9)$-ZCCS with boundary auto-correlation $\pm 81$ at $\tau = 9$, and proving
     impossibility of the transposed parameter tuples $(nq, q, q, nq)$ and $(18, 9, 9, 18)$
     printed in `main.tex:319, 367`.
4. **Special-case parameter families (`remark1_three_mul_two_pow`,
   `remark1_prod_primes_mul_two_pow`, `remark1_pos_mul_two_pow`)**:
   - Formalizing Remark 1 (`main.tex:399-401`) covering lengths $3 \cdot 2^r$,
     $(\prod_{i = 1}^L p_i) 2^r$, and $R \cdot 2^r$ for any $R \ge 1$.

## References

* G. Ghosh and S. Pathak, *Construction of CCC and ZCCS Through Additive Characters Over Galois
  Field*, `arXiv:2402.09757v1` (2024), Section 4.
-/

@[expose] public section

open scoped BigOperators
open PaperLib

namespace Papers.arxiv_2402_09757

/-! ### 1. Mixed-Radix Block Weights and ZCCS Sequence Construction -/

section ZCCSDefinitions

/-- Mixed-radix phase weight
$w_{\mathbf{c}}(\beta) = \prod_{m = 0}^{L - 1} \omega_{P_m}^{c_m \beta_m}$ for block index
$\beta \in \mathrm{Fin}\,(\prod_{m = 0}^{L - 1} P_m)$ and phase parameter
$\mathbf{c} \in \prod_{m = 0}^{L - 1} \mathrm{Fin}\,(P_m)$. -/
noncomputable def zccsBlockWeight {L : ℕ} (P : Fin L → ℕ) (hP : ∀ m : Fin L, 0 < P m)
    (c : (m : Fin L) → Fin (P m)) (β : Fin (∏ m : Fin L, P m)) : ℂ :=
  ∏ m : Fin L,
    InformationTheory.rootOfUnity (P m) (hP m)
      (((c m).val : ZMod (P m)) *
        ((InformationTheory.mixedRadixDigit P hP β m).val : ZMod (P m)))

/-- Definitional formula for `zccsBlockWeight`. -/
theorem zccsBlockWeight_def {L : ℕ} (P : Fin L → ℕ) (hP : ∀ m : Fin L, 0 < P m)
    (c : (m : Fin L) → Fin (P m)) (β : Fin (∏ m : Fin L, P m)) :
    zccsBlockWeight P hP c β =
      ∏ m : Fin L,
        InformationTheory.rootOfUnity (P m) (hP m)
          (((c m).val : ZMod (P m)) *
            ((InformationTheory.mixedRadixDigit P hP β m).val : ZMod (P m))) := rfl

/-- Evaluation of `zccsBlockWeight`. -/
@[simp, grind =]
theorem zccsBlockWeight_apply {L : ℕ} (P : Fin L → ℕ) (hP : ∀ m : Fin L, 0 < P m)
    (c : (m : Fin L) → Fin (P m)) (β : Fin (∏ m : Fin L, P m)) :
    zccsBlockWeight P hP c β =
      ∏ m : Fin L,
        InformationTheory.rootOfUnity (P m) (hP m)
          (((c m).val : ZMod (P m)) *
            ((InformationTheory.mixedRadixDigit P hP β m).val : ZMod (P m))) := rfl

/-- Unimodularity $\lvert w_{\mathbf{c}}(\beta) \rvert = 1$ of every block phase weight. -/
theorem norm_zccsBlockWeight {L : ℕ} (P : Fin L → ℕ) (hP : ∀ m : Fin L, 0 < P m)
    (c : (m : Fin L) → Fin (P m)) (β : Fin (∏ m : Fin L, P m)) :
    ‖zccsBlockWeight P hP c β‖ = 1 := by
  rw [zccsBlockWeight_def, norm_prod]
  exact Finset.prod_eq_one fun m _ ↦ InformationTheory.norm_rootOfUnity (hP m) _

/-- Orthogonality of block phase weights across all blocks $\beta \in \mathrm{Fin}\,n$:
$$\sum_{\beta = 0}^{n - 1} w_{\mathbf{c}_1}(\beta) \overline{w_{\mathbf{c}_2}(\beta)} =
\begin{cases} n, & \mathbf{c}_1 = \mathbf{c}_2, \\ 0, & \mathbf{c}_1 \neq \mathbf{c}_2.
\end{cases}$$ -/
theorem sum_zccsBlockWeight_mul_star_eq_ite {L : ℕ} (P : Fin L → ℕ) (hP : ∀ m : Fin L, 0 < P m)
    (c₁ c₂ : (m : Fin L) → Fin (P m)) [Decidable (c₁ = c₂)] :
    (∑ β : Fin (∏ m : Fin L, P m),
      zccsBlockWeight P hP c₁ β * star (zccsBlockWeight P hP c₂ β)) =
      if c₁ = c₂ then ((∏ m : Fin L, P m : ℕ) : ℂ) else 0 := by
  classical
  have hterm : ∀ β : Fin (∏ m : Fin L, P m),
      zccsBlockWeight P hP c₁ β * star (zccsBlockWeight P hP c₂ β) =
        ∏ m : Fin L,
          InformationTheory.rootOfUnity (P m) (hP m)
            ((((c₁ m).val : ZMod (P m)) - ((c₂ m).val : ZMod (P m))) *
              ((InformationTheory.mixedRadixDigit P hP β m).val : ZMod (P m))) := by
    intro β
    simp only [zccsBlockWeight_def]
    change (∏ m : Fin L, _) * starRingEnd ℂ (∏ m : Fin L, _) = _
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    change InformationTheory.rootOfUnity (P m) (hP m) _ *
      star (InformationTheory.rootOfUnity (P m) (hP m) _) = _
    rw [InformationTheory.rootOfUnity_mul_star (hP m)]
    congr 1
    ring
  simp_rw [hterm]
  rw [InformationTheory.sum_prod_rootOfUnity_mixedRadix_eq_ite P hP c₁ c₂]
  by_cases h : c₁ = c₂ <;> simp [h]

/-- **Section 4 (`main.tex:310-313`)**: the extended sequence
$\psi(G^{\mathbf{c}}_{k,l}) \in \mathbb{C}^{n p^r}$ of length $n p^r$ ($n = \prod_m P_m$),
realized as the block modulation of `cccSeq p r α k l` by `zccsBlockWeight P hP c`. -/
noncomputable def zccsSeq (p r L : ℕ) [Fact p.Prime] {F : Type*}
    [Field F] [Algebra (ZMod p) F] (P : Fin L → ℕ) (hP : ∀ m : Fin L, 0 < P m)
    (α : F) (c : (m : Fin L) → Fin (P m)) (k l : Fin (p ^ r)) :
    Fin ((∏ m : Fin L, P m) * p ^ r) → ℂ :=
  InformationTheory.blockModSeq (Nat.pow_pos (Fact.out : p.Prime).pos)
    (cccSeq p r α k l) (zccsBlockWeight P hP c)

/-- Definitional formula for `zccsSeq`. -/
theorem zccsSeq_def (p r L : ℕ) [Fact p.Prime] {F : Type*}
    [Field F] [Algebra (ZMod p) F] (P : Fin L → ℕ) (hP : ∀ m : Fin L, 0 < P m)
    (α : F) (c : (m : Fin L) → Fin (P m)) (k l : Fin (p ^ r)) :
    zccsSeq p r L P hP α c k l =
      InformationTheory.blockModSeq (Nat.pow_pos (Fact.out : p.Prime).pos)
        (cccSeq p r α k l) (zccsBlockWeight P hP c) := rfl

/-- Explicit mixed-radix evaluation
$G^{\mathbf{c}}_{k,l}(\beta p^r + i) = S_{k,l}(i) \prod_{m = 0}^{L - 1} \omega_{P_m}^{c_m \beta_m}$
at coordinate $i' = \beta p^r + i$. -/
theorem zccsSeq_mul_add (p r L : ℕ) [Fact p.Prime] {F : Type*}
    [Field F] [Algebra (ZMod p) F] (P : Fin L → ℕ) (hP : ∀ m : Fin L, 0 < P m)
    (α : F) (c : (m : Fin L) → Fin (P m)) (k l : Fin (p ^ r))
    (β : Fin (∏ m : Fin L, P m)) (i : Fin (p ^ r))
    (h : β.val * p ^ r + i.val < (∏ m : Fin L, P m) * p ^ r) :
    zccsSeq p r L P hP α c k l ⟨β.val * p ^ r + i.val, h⟩ =
      cccEntry p r α k l i *
        ∏ m : Fin L,
          InformationTheory.rootOfUnity (P m) (hP m)
            (((c m).val : ZMod (P m)) *
              ((InformationTheory.mixedRadixDigit P hP β m).val : ZMod (P m))) := by
  rw [zccsSeq_def, InformationTheory.blockModSeq_mul_add]
  rfl

/-- Unimodularity $\lvert G^{\mathbf{c}}_{k,l}(i') \rvert = 1$ of every ZCCS sequence entry. -/
@[simp]
theorem norm_zccsSeq (p r L : ℕ) [Fact p.Prime] {F : Type*}
    [Field F] [Algebra (ZMod p) F] (P : Fin L → ℕ) (hP : ∀ m : Fin L, 0 < P m)
    (α : F) (c : (m : Fin L) → Fin (P m)) (k l : Fin (p ^ r))
    (i' : Fin ((∏ m : Fin L, P m) * p ^ r)) :
    ‖zccsSeq p r L P hP α c k l i'‖ = 1 := by
  rw [zccsSeq_def, InformationTheory.blockModSeq_apply, norm_mul, cccSeq_apply, norm_cccEntry,
    norm_zccsBlockWeight, mul_one]

/-- Component code matrix $\psi(G^{\mathbf{c}}_k) \in \mathbb{C}^{p^r \times n p^r}$ whose
$l$-th row is $\psi(G^{\mathbf{c}}_{k,l})$. -/
noncomputable def zccsCode (p r L : ℕ) [Fact p.Prime] {F : Type*}
    [Field F] [Algebra (ZMod p) F] (P : Fin L → ℕ) (hP : ∀ m : Fin L, 0 < P m)
    (α : F) (c : (m : Fin L) → Fin (P m)) (k : Fin (p ^ r)) :
    Matrix (Fin (p ^ r)) (Fin ((∏ m : Fin L, P m) * p ^ r)) ℂ :=
  Matrix.of fun l i' ↦ zccsSeq p r L P hP α c k l i'

/-- Definitional formula for `zccsCode`. -/
theorem zccsCode_def (p r L : ℕ) [Fact p.Prime] {F : Type*}
    [Field F] [Algebra (ZMod p) F] (P : Fin L → ℕ) (hP : ∀ m : Fin L, 0 < P m)
    (α : F) (c : (m : Fin L) → Fin (P m)) (k : Fin (p ^ r)) :
    zccsCode p r L P hP α c k = Matrix.of fun l i' ↦ zccsSeq p r L P hP α c k l i' := rfl

/-- Evaluation of `zccsCode` at row $l$ and column $i'$. -/
@[simp, grind =]
theorem zccsCode_apply (p r L : ℕ) [Fact p.Prime] {F : Type*}
    [Field F] [Algebra (ZMod p) F] (P : Fin L → ℕ) (hP : ∀ m : Fin L, 0 < P m)
    (α : F) (c : (m : Fin L) → Fin (P m)) (k l : Fin (p ^ r))
    (i' : Fin ((∏ m : Fin L, P m) * p ^ r)) :
    zccsCode p r L P hP α c k l i' = zccsSeq p r L P hP α c k l i' := rfl

/-- Row identification `(zccsCode p r L P hP α c k) l = zccsSeq p r L P hP α c k l`. -/
theorem zccsCode_row (p r L : ℕ) [Fact p.Prime] {F : Type*}
    [Field F] [Algebra (ZMod p) F] (P : Fin L → ℕ) (hP : ∀ m : Fin L, 0 < P m)
    (α : F) (c : (m : Fin L) → Fin (P m)) (k l : Fin (p ^ r)) :
    zccsCode p r L P hP α c k l = zccsSeq p r L P hP α c k l := rfl

/-- Bijection `Fin ((∏ m : Fin L, P m) * q) ≃ ((m : Fin L) → Fin (P m)) × Fin q` indexing the
$n q$ code sets $(\mathbf{c}, k)$ in Theorem 2. -/
def zccsIndexEquiv (q L : ℕ) (hq : 0 < q) (P : Fin L → ℕ) (hP : ∀ m : Fin L, 0 < P m) :
    Fin ((∏ m : Fin L, P m) * q) ≃ ((m : Fin L) → Fin (P m)) × Fin q where
  toFun u :=
    (InformationTheory.mixedRadixDigit P hP ⟨u.val / q, (Nat.div_lt_iff_lt_mul hq).mpr u.isLt⟩,
      ⟨u.val % q, Nat.mod_lt _ hq⟩)
  invFun ck :=
    ⟨((InformationTheory.mixedRadixEquiv P hP).symm ck.1).val * q + ck.2.val, by
      have h1 := ((InformationTheory.mixedRadixEquiv P hP).symm ck.1).isLt
      have h2 := ck.2.isLt
      nlinarith⟩
  left_inv u := by
    ext
    dsimp only
    rw [InformationTheory.mixedRadixEquiv_symm_val,
      InformationTheory.sum_mixedRadixDigit_mul_stride]
    exact Nat.div_add_mod' u.val q
  right_inv ck := by
    rcases ck with ⟨c, k⟩
    let β := (InformationTheory.mixedRadixEquiv P hP).symm c
    have hdiv : (β.val * q + k.val) / q = β.val := by
      rw [mul_comm β.val q, Nat.mul_add_div hq, Nat.div_eq_of_lt k.isLt, add_zero]
    have hmod : (β.val * q + k.val) % q = k.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt k.isLt]
    refine Prod.ext ?_ (Fin.ext hmod)
    have hβ : (⟨(β.val * q + k.val) / q,
        (Nat.div_lt_iff_lt_mul hq).mpr (by nlinarith [β.isLt, k.isLt])⟩ :
        Fin (∏ m : Fin L, P m)) = β := Fin.ext hdiv
    change InformationTheory.mixedRadixDigit P hP _ = c
    rw [hβ, ← InformationTheory.mixedRadixEquiv_apply P hP β]
    exact (InformationTheory.mixedRadixEquiv P hP).apply_symm_apply c

/-- Second projection of `zccsIndexEquiv`. -/
@[simp, grind =]
theorem zccsIndexEquiv_snd (q L : ℕ) (hq : 0 < q) (P : Fin L → ℕ) (hP : ∀ m : Fin L, 0 < P m)
    (u : Fin ((∏ m : Fin L, P m) * q)) :
    (zccsIndexEquiv q L hq P hP u).2 = ⟨u.val % q, Nat.mod_lt _ hq⟩ := rfl

/-- Inverse evaluation of `zccsIndexEquiv` at `(c, k)`. -/
theorem zccsIndexEquiv_symm_apply (q L : ℕ) (hq : 0 < q) (P : Fin L → ℕ)
    (hP : ∀ m : Fin L, 0 < P m) (c : (m : Fin L) → Fin (P m)) (k : Fin q) :
    zccsIndexEquiv q L hq P hP ((zccsIndexEquiv q L hq P hP).symm (c, k)) = (c, k) :=
  (zccsIndexEquiv q L hq P hP).right_inv (c, k)

/-- ZCCS code set $T = \{\psi(G^{\mathbf{c}}_k) : 0 \le k < p^r, 0 \le c_m < P_m\}$ of
cardinality $n p^r$. -/
noncomputable def zccsCodeSet (p r L : ℕ) [Fact p.Prime] {F : Type*}
    [Field F] [Algebra (ZMod p) F] (P : Fin L → ℕ) (hP : ∀ m : Fin L, 0 < P m)
    (α : F) :
    Fin ((∏ m : Fin L, P m) * p ^ r) →
      Matrix (Fin (p ^ r)) (Fin ((∏ m : Fin L, P m) * p ^ r)) ℂ :=
  fun u ↦
    let ck := zccsIndexEquiv (p ^ r) L (Nat.pow_pos (Fact.out : p.Prime).pos) P hP u
    zccsCode p r L P hP α ck.1 ck.2

/-- Definitional formula for `zccsCodeSet`. -/
theorem zccsCodeSet_def (p r L : ℕ) [Fact p.Prime] {F : Type*}
    [Field F] [Algebra (ZMod p) F] (P : Fin L → ℕ) (hP : ∀ m : Fin L, 0 < P m)
    (α : F) :
    zccsCodeSet p r L P hP α = fun u ↦
      let ck := zccsIndexEquiv (p ^ r) L (Nat.pow_pos (Fact.out : p.Prime).pos) P hP u
      zccsCode p r L P hP α ck.1 ck.2 := rfl

/-- Evaluation of `zccsCodeSet` at `(c, k)` via `(zccsIndexEquiv ...).symm (c, k)`. -/
@[simp, grind =]
theorem zccsCodeSet_symm (p r L : ℕ) [Fact p.Prime] {F : Type*}
    [Field F] [Algebra (ZMod p) F] (P : Fin L → ℕ) (hP : ∀ m : Fin L, 0 < P m)
    (α : F) (c : (m : Fin L) → Fin (P m)) (k : Fin (p ^ r)) :
    zccsCodeSet p r L P hP α
      ((zccsIndexEquiv (p ^ r) L (Nat.pow_pos (Fact.out : p.Prime).pos) P hP).symm (c, k)) =
      zccsCode p r L P hP α c k := by
  simp [zccsCodeSet_def]

end ZCCSDefinitions

/-! ### 2. Correlation Factorization and Theorem 2 (Repaired Optimal $(nq, q, nq, q)$-ZCCS) -/

section ZCCSTheorem2

/-- **Section 4 (Equation (11))**: for $0 < \tau < p^r$, the aperiodic cross-correlation sum
between $\psi(G^{\mathbf{c}_1}_{k_1})$ and $\psi(G^{\mathbf{c}_2}_{k_2})$ satisfies
$$\Phi(\psi(G^{\mathbf{c}_1}_{k_1}), \psi(G^{\mathbf{c}_2}_{k_2}))(\tau) =
\Phi(\psi(S_{k_1}), \psi(S_{k_2}))(\tau)
  \sum_{\beta = 0}^{n - 1} w_{\mathbf{c}_1}(\beta) \overline{w_{\mathbf{c}_2}(\beta)} +
\Phi(\psi(S_{k_1}), \psi(S_{k_2}))(\tau - p^r)
  \sum_{\beta = 0}^{n - 2} w_{\mathbf{c}_1}(\beta) \overline{w_{\mathbf{c}_2}(\beta + 1)}.$$ -/
theorem codeSetACCS_zccsCode_of_pos_lt (p r L : ℕ) [Fact p.Prime] {F : Type*}
    [Field F] [Algebra (ZMod p) F] (P : Fin L → ℕ) (hP : ∀ m : Fin L, 0 < P m)
    (α : F) (c₁ c₂ : (m : Fin L) → Fin (P m)) (k₁ k₂ : Fin (p ^ r))
    {τ : ℤ} (hpos : 0 < τ) (hlt : τ < ((p ^ r : ℕ) : ℤ)) :
    codeSetACCS (zccsCode p r L P hP α c₁ k₁) (zccsCode p r L P hP α c₂ k₂) τ =
      codeSetACCS (cccCode p r α k₁) (cccCode p r α k₂) τ *
        (∑ β : Fin (∏ m : Fin L, P m),
          zccsBlockWeight P hP c₁ β * star (zccsBlockWeight P hP c₂ β)) +
      codeSetACCS (cccCode p r α k₁) (cccCode p r α k₂) (τ - ((p ^ r : ℕ) : ℤ)) *
        (∑ β : Fin ((∏ m : Fin L, P m) - 1),
          zccsBlockWeight P hP c₁ ⟨β.val, Nat.lt_of_lt_pred β.isLt⟩ *
            star (zccsBlockWeight P hP c₂ ⟨β.val + 1, Nat.add_lt_of_lt_sub β.isLt⟩)) := by
  have hq : 0 < p ^ r := Nat.pow_pos (Fact.out : p.Prime).pos
  rw [codeSetACCS_def]
  have hrow : ∀ l : Fin (p ^ r),
      accf (zccsCode p r L P hP α c₁ k₁ l) (zccsCode p r L P hP α c₂ k₂ l) τ =
        accf (cccCode p r α k₁ l) (cccCode p r α k₂ l) τ *
          (∑ β : Fin (∏ m : Fin L, P m),
            zccsBlockWeight P hP c₁ β * star (zccsBlockWeight P hP c₂ β)) +
        accf (cccCode p r α k₁ l) (cccCode p r α k₂ l) (τ - ((p ^ r : ℕ) : ℤ)) *
          (∑ β : Fin ((∏ m : Fin L, P m) - 1),
            zccsBlockWeight P hP c₁ ⟨β.val, Nat.lt_of_lt_pred β.isLt⟩ *
              star (zccsBlockWeight P hP c₂ ⟨β.val + 1, Nat.add_lt_of_lt_sub β.isLt⟩)) := by
    intro l
    rw [accf_eq_aperiodicCrossCorr_neg, accf_eq_aperiodicCrossCorr_neg,
      accf_eq_aperiodicCrossCorr_neg]
    have hshift : -(τ - ((p ^ r : ℕ) : ℤ)) = -τ + ((p ^ r : ℕ) : ℤ) := by ring
    rw [hshift]
    exact InformationTheory.aperiodicCrossCorr_blockModSeq_of_neg_gt hq
      (cccSeq p r α k₁ l) (cccSeq p r α k₂ l)
      (zccsBlockWeight P hP c₁) (zccsBlockWeight P hP c₂) (by omega) (by omega)
  simp_rw [hrow, Finset.sum_add_distrib, ← Finset.sum_mul]
  rfl

/-- **Section 4 (Equation (12))**: vanishing of `codeSetACCS` for all nonzero shifts in the zero
correlation zone $0 < \lvert \tau \rvert < p^r$. -/
theorem codeSetACCS_zccsCode_of_abs_pos_lt (p r L : ℕ) [Fact p.Prime] {F : Type*}
    [Field F] [Fintype F] [Algebra (ZMod p) F] (hcard : Fintype.card F = p ^ r)
    (P : Fin L → ℕ) (hP : ∀ m : Fin L, 0 < P m)
    {α : F} (hα : IsPrimitiveRoot α (p ^ r - 1))
    (c₁ c₂ : (m : Fin L) → Fin (P m)) (k₁ k₂ : Fin (p ^ r))
    {τ : ℤ} (h1 : 1 ≤ |τ|) (hlt : |τ| < ((p ^ r : ℕ) : ℤ)) :
    codeSetACCS (zccsCode p r L P hP α c₁ k₁) (zccsCode p r L P hP α c₂ k₂) τ = 0 := by
  by_cases hpos : 0 < τ
  · have hlt' : τ < ((p ^ r : ℕ) : ℤ) := by
      rwa [abs_of_pos hpos] at hlt
    rw [codeSetACCS_zccsCode_of_pos_lt p r L P hP α c₁ c₂ k₁ k₂ hpos hlt']
    have hne1 : ¬ (k₁ = k₂ ∧ τ = 0) := fun h ↦ by omega
    have hne2 : ¬ (k₁ = k₂ ∧ τ - ((p ^ r : ℕ) : ℤ) = 0) := fun h ↦ by omega
    rw [codeSetACCS_cccCode p r hcard hα k₁ k₂ τ, ite_eq_right hne1,
      codeSetACCS_cccCode p r hcard hα k₁ k₂ (τ - ((p ^ r : ℕ) : ℤ)), ite_eq_right hne2,
      zero_mul, zero_mul, add_zero]
  · have hneg : 0 < -τ := by
      rcases abs_choice τ with h | h <;> omega
    have hlt' : -τ < ((p ^ r : ℕ) : ℤ) := by
      rwa [abs_of_neg (by omega)] at hlt
    have hsym := codeSetACCS_neg (zccsCode p r L P hP α c₁ k₁) (zccsCode p r L P hP α c₂ k₂) (-τ)
    rw [neg_neg] at hsym
    rw [hsym, codeSetACCS_zccsCode_of_pos_lt p r L P hP α c₂ c₁ k₂ k₁ hneg hlt']
    have hne1 : ¬ (k₂ = k₁ ∧ -τ = 0) := fun h ↦ by omega
    have hne2 : ¬ (k₂ = k₁ ∧ -τ - ((p ^ r : ℕ) : ℤ) = 0) := fun h ↦ by omega
    rw [codeSetACCS_cccCode p r hcard hα k₂ k₁ (-τ), ite_eq_right hne1,
      codeSetACCS_cccCode p r hcard hα k₂ k₁ (-τ - ((p ^ r : ℕ) : ℤ)), ite_eq_right hne2,
      zero_mul, zero_mul, add_zero, star_zero]

/-- **Section 4 (Equations (13)–(15))**: zero-shift aperiodic cross-correlation sum
$\Phi(\psi(G^{\mathbf{c}_1}_{k_1}), \psi(G^{\mathbf{c}_2}_{k_2}))(0) = n q^2$ if
$(\mathbf{c}_1, k_1) = (\mathbf{c}_2, k_2)$ and $0$ otherwise. -/
theorem codeSetACCS_zccsCode_zero (p r L : ℕ) [Fact p.Prime] {F : Type*}
    [Field F] [Fintype F] [Algebra (ZMod p) F] (hcard : Fintype.card F = p ^ r)
    (P : Fin L → ℕ) (hP : ∀ m : Fin L, 0 < P m)
    {α : F} (hα : IsPrimitiveRoot α (p ^ r - 1))
    (c₁ c₂ : (m : Fin L) → Fin (P m)) (k₁ k₂ : Fin (p ^ r))
    [Decidable (c₁ = c₂)] :
    codeSetACCS (zccsCode p r L P hP α c₁ k₁) (zccsCode p r L P hP α c₂ k₂) 0 =
      if c₁ = c₂ ∧ k₁ = k₂ then
        ((p ^ r * ((∏ m : Fin L, P m) * p ^ r) : ℕ) : ℂ)
      else 0 := by
  classical
  have hq : 0 < p ^ r := Nat.pow_pos (Fact.out : p.Prime).pos
  rw [codeSetACCS_def]
  have hrow : ∀ l : Fin (p ^ r),
      accf (zccsCode p r L P hP α c₁ k₁ l) (zccsCode p r L P hP α c₂ k₂ l) 0 =
        accf (cccCode p r α k₁ l) (cccCode p r α k₂ l) 0 *
          (∑ β : Fin (∏ m : Fin L, P m),
            zccsBlockWeight P hP c₁ β * star (zccsBlockWeight P hP c₂ β)) := by
    intro l
    rw [accf_eq_aperiodicCrossCorr_neg, accf_eq_aperiodicCrossCorr_neg, neg_zero]
    exact InformationTheory.aperiodicCrossCorr_blockModSeq_zero hq
      (cccSeq p r α k₁ l) (cccSeq p r α k₂ l)
      (zccsBlockWeight P hP c₁) (zccsBlockWeight P hP c₂)
  simp_rw [hrow, ← Finset.sum_mul]
  have hccc : (∑ l : Fin (p ^ r), accf (cccCode p r α k₁ l) (cccCode p r α k₂ l) 0) =
      codeSetACCS (cccCode p r α k₁) (cccCode p r α k₂) 0 := rfl
  rw [hccc, codeSetACCS_cccCode p r hcard hα k₁ k₂ 0, sum_zccsBlockWeight_mul_star_eq_ite]
  by_cases hc : c₁ = c₂ <;> by_cases hk : k₁ = k₂
  · subst hc hk
    simp only [and_self, ↓reduceIte]
    push_cast
    ring
  · have hne : ¬ (c₁ = c₂ ∧ k₁ = k₂) := fun h ↦ hk h.2
    rw [ite_eq_right hne]
    simp [hc, hk]
  · have hne : ¬ (c₁ = c₂ ∧ k₁ = k₂) := fun h ↦ hc h.1
    rw [ite_eq_right hne]
    simp [hc, hk]
  · have hne : ¬ (c₁ = c₂ ∧ k₁ = k₂) := fun h ↦ hc h.1
    rw [ite_eq_right hne]
    simp [hc, hk]

/-- Block-boundary aperiodic cross-correlation sum at lag $\tau = p^r$:
$$\Phi(\psi(G^{\mathbf{c}_1}_{k_1}), \psi(G^{\mathbf{c}_2}_{k_2}))(p^r) =
\Phi(\psi(S_{k_1}), \psi(S_{k_2}))(0)
  \sum_{\beta = 0}^{n - 2} w_{\mathbf{c}_1}(\beta) \overline{w_{\mathbf{c}_2}(\beta + 1)}.$$ -/
theorem codeSetACCS_zccsCode_at_q (p r L : ℕ) [Fact p.Prime] {F : Type*}
    [Field F] [Fintype F] [Algebra (ZMod p) F] (hcard : Fintype.card F = p ^ r)
    (P : Fin L → ℕ) (hP : ∀ m : Fin L, 0 < P m)
    {α : F} (hα : IsPrimitiveRoot α (p ^ r - 1))
    (c₁ c₂ : (m : Fin L) → Fin (P m)) (k₁ k₂ : Fin (p ^ r)) :
    codeSetACCS (zccsCode p r L P hP α c₁ k₁) (zccsCode p r L P hP α c₂ k₂)
      ((p ^ r : ℕ) : ℤ) =
      (if k₁ = k₂ then (((p ^ r) * (p ^ r) : ℕ) : ℂ) else 0) *
        (∑ β : Fin ((∏ m : Fin L, P m) - 1),
          zccsBlockWeight P hP c₁ ⟨β.val, Nat.lt_of_lt_pred β.isLt⟩ *
            star (zccsBlockWeight P hP c₂ ⟨β.val + 1, Nat.add_lt_of_lt_sub β.isLt⟩)) := by
  have hq : 0 < p ^ r := Nat.pow_pos (Fact.out : p.Prime).pos
  rw [codeSetACCS_def]
  have hrow : ∀ l : Fin (p ^ r),
      accf (zccsCode p r L P hP α c₁ k₁ l) (zccsCode p r L P hP α c₂ k₂ l) ((p ^ r : ℕ) : ℤ) =
        accf (cccCode p r α k₁ l) (cccCode p r α k₂ l) 0 *
          (∑ β : Fin ((∏ m : Fin L, P m) - 1),
            zccsBlockWeight P hP c₁ ⟨β.val, Nat.lt_of_lt_pred β.isLt⟩ *
              star (zccsBlockWeight P hP c₂ ⟨β.val + 1, Nat.add_lt_of_lt_sub β.isLt⟩)) := by
    intro l
    rw [accf_eq_aperiodicCrossCorr_neg, accf_eq_aperiodicCrossCorr_neg, neg_zero]
    exact InformationTheory.aperiodicCrossCorr_blockModSeq_neg_eq hq
      (cccSeq p r α k₁ l) (cccSeq p r α k₂ l)
      (zccsBlockWeight P hP c₁) (zccsBlockWeight P hP c₂)
  simp_rw [hrow, ← Finset.sum_mul]
  have hccc : (∑ l : Fin (p ^ r), accf (cccCode p r α k₁ l) (cccCode p r α k₂ l) 0) =
      codeSetACCS (cccCode p r α k₁) (cccCode p r α k₂) 0 := rfl
  rw [hccc, codeSetACCS_cccCode p r hcard hα k₁ k₂ 0]
  simp

/-- **Theorem 2 (`arXiv:2402.09757v1`, Section 4, ZCCS verification)**: for prime $p$, $r \in
\mathbb{N}$, $L$ primes $P_0, \dots, P_{L-1}$ with product $n = \prod_{m = 0}^{L - 1} P_m$,
finite field $F = GF(p^r)$, and primitive element $\alpha \in F^*$, the code set $T$ forms an
aperiodic $(n p^r, p^r, n p^r, p^r)$-ZCCS. -/
theorem theorem2_zccs (p r L : ℕ) [Fact p.Prime] {F : Type*}
    [Field F] [Fintype F] [Algebra (ZMod p) F] (hcard : Fintype.card F = p ^ r)
    (P : Fin L → ℕ) (hP : ∀ m : Fin L, (P m).Prime)
    {α : F} (hα : IsPrimitiveRoot α (p ^ r - 1)) :
    IsZCCS ((∏ m : Fin L, P m) * p ^ r) (p ^ r) ((∏ m : Fin L, P m) * p ^ r) (p ^ r)
      (zccsCodeSet p r L P (fun m ↦ (hP m).pos) α) := by
  classical
  have hPpos : ∀ m : Fin L, 0 < P m := fun m ↦ (hP m).pos
  have hq : 0 < p ^ r := Nat.pow_pos (Fact.out : p.Prime).pos
  refine ⟨fun u₁ u₂ ↦ ?_, fun u₁ u₂ τ h1 hlt ↦ ?_⟩
  · simp only [zccsCodeSet_def]
    rw [codeSetACCS_zccsCode_zero p r L hcard P hPpos hα]
    have hinj :
        ((zccsIndexEquiv (p ^ r) L hq P hPpos u₁).1 = (zccsIndexEquiv (p ^ r) L hq P hPpos u₂).1 ∧
          (zccsIndexEquiv (p ^ r) L hq P hPpos u₁).2 =
            (zccsIndexEquiv (p ^ r) L hq P hPpos u₂).2) ↔
        u₁ = u₂ := by
      rw [← Prod.ext_iff, (zccsIndexEquiv (p ^ r) L hq P hPpos).apply_eq_iff_eq]
    by_cases hu : u₁ = u₂
    · have hpair := hinj.mpr hu
      rw [ite_eq_left hpair, ite_eq_left hu]
    · have hpair : ¬ ((zccsIndexEquiv (p ^ r) L hq P hPpos u₁).1 =
          (zccsIndexEquiv (p ^ r) L hq P hPpos u₂).1 ∧
          (zccsIndexEquiv (p ^ r) L hq P hPpos u₁).2 =
            (zccsIndexEquiv (p ^ r) L hq P hPpos u₂).2) :=
        fun h ↦ hu (hinj.mp h)
      rw [ite_eq_right hpair, ite_eq_right hu]
  · simp only [zccsCodeSet_def]
    exact codeSetACCS_zccsCode_of_abs_pos_lt p r L hcard P hPpos hα _ _ _ _ h1 hlt

/-- **Theorem 2 (`arXiv:2402.09757v1`, Section 4, Repaired Optimality)**: the code set $T$ of
Theorem 2 achieves equality in the tight Liu–Guan–Ng–Chen bound and therefore forms an optimal
aperiodic $(n p^r, p^r, n p^r, p^r)$-ZCCS (repaired from the transposed parameter tuple
$(nq, q, q, nq)$ printed in `main.tex:319`). -/
theorem theorem2_optimal_zccs (p r L : ℕ) [Fact p.Prime] {F : Type*}
    [Field F] [Fintype F] [Algebra (ZMod p) F] (hcard : Fintype.card F = p ^ r)
    (P : Fin L → ℕ) (hP : ∀ m : Fin L, (P m).Prime)
    {α : F} (hα : IsPrimitiveRoot α (p ^ r - 1)) :
    IsOptimalZCCS ((∏ m : Fin L, P m) * p ^ r) (p ^ r) ((∏ m : Fin L, P m) * p ^ r) (p ^ r)
      (zccsCodeSet p r L P (fun m ↦ (hP m).pos) α) := by
  have hPpos : ∀ m : Fin L, 0 < P m := fun m ↦ (hP m).pos
  have hq : 1 ≤ p ^ r := Nat.pow_pos (Fact.out : p.Prime).pos
  have hn : 1 ≤ ∏ m : Fin L, P m := Finset.prod_pos fun m _ ↦ hPpos m
  have hl : 1 ≤ (∏ m : Fin L, P m) * p ^ r := Nat.mul_pos hn hq
  have hdvd : p ^ r ∣ (∏ m : Fin L, P m) * p ^ r := dvd_mul_left _ _
  refine isOptimalZCCS_of_dvd hl hq hdvd (theorem2_zccs p r L hcard P hP hα) ?_
  rw [Nat.mul_div_cancel _ hq, mul_comm]

/-- Existence corollary of Theorem 2: for every prime $p$, $r \ge 1$, and $L$ primes
$P_0, \dots, P_{L-1}$ with $n = \prod_{m = 0}^{L - 1} P_m$, there exists a unimodular optimal
aperiodic $(n p^r, p^r, n p^r, p^r)$-ZCCS. -/
theorem theorem2_exists_optimal_zccs (p r L : ℕ) [Fact p.Prime] (hr : 1 ≤ r)
    (P : Fin L → ℕ) (hP : ∀ m : Fin L, (P m).Prime) :
    ∃ D : Fin ((∏ m : Fin L, P m) * p ^ r) →
        Matrix (Fin (p ^ r)) (Fin ((∏ m : Fin L, P m) * p ^ r)) ℂ,
      (∀ u ν i', ‖D u ν i'‖ = 1) ∧
      IsOptimalZCCS ((∏ m : Fin L, P m) * p ^ r) (p ^ r)
        ((∏ m : Fin L, P m) * p ^ r) (p ^ r) D := by
  let _ : Fintype (GaloisField p r) := Fintype.ofFinite (GaloisField p r)
  have hnat : Nat.card (GaloisField p r) = p ^ r := GaloisField.card p r (by omega)
  have hcard : Fintype.card (GaloisField p r) = p ^ r :=
    (Nat.card_eq_fintype_card (α := GaloisField p r)).symm.trans hnat
  obtain ⟨α, hα⟩ := exists_isPrimitiveRoot_of_card p r hcard
  have hPpos : ∀ m : Fin L, 0 < P m := fun m ↦ (hP m).pos
  refine ⟨zccsCodeSet p r L P hPpos α, fun u ν i' ↦ ?_,
    theorem2_optimal_zccs p r L hcard P hP hα⟩
  simp [zccsCodeSet_def, zccsCode_apply, norm_zccsSeq]

private lemma prod_fin_getElem (l : List ℕ) :
    (∏ m : Fin l.length, l[m]) = l.prod := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    change (∏ m : Fin (xs.length + 1), (x :: xs)[m]) = (x :: xs).prod
    rw [Fin.prod_univ_succ, List.prod_cons]
    exact congrArg (x * ·) ih

/-- Arbitrary positive integer extension (`main.tex:113, 405`): for **every** prime $p$, $r \ge 1$,
and arbitrary positive integer $n \ge 1$ (including $n = 1$), there exists a unimodular optimal
aperiodic $(n p^r, p^r, n p^r, p^r)$-ZCCS. -/
theorem theorem2_exists_optimal_zccs_of_pos (p r : ℕ) [Fact p.Prime] (hr : 1 ≤ r)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ D : Fin (n * p ^ r) → Matrix (Fin (p ^ r)) (Fin (n * p ^ r)) ℂ,
      (∀ u ν i', ‖D u ν i'‖ = 1) ∧
      IsOptimalZCCS (n * p ^ r) (p ^ r) (n * p ^ r) (p ^ r) D := by
  let L : ℕ := n.primeFactorsList.length
  let P : Fin L → ℕ := fun m ↦ n.primeFactorsList[m]
  have hP : ∀ m : Fin L, (P m).Prime :=
    fun m ↦ Nat.prime_of_mem_primeFactorsList (List.getElem_mem m.isLt)
  have hprod : (∏ m : Fin L, P m) = n :=
    (prod_fin_getElem n.primeFactorsList).trans (Nat.prod_primeFactorsList (by omega))
  obtain ⟨D, hnorm, hopt⟩ := theorem2_exists_optimal_zccs p r L hr P hP
  refine ⟨fun u ↦ Matrix.of fun ν i' ↦
      D ⟨u.val, by rw [hprod]; exact u.isLt⟩ ν ⟨i'.val, by rw [hprod]; exact i'.isLt⟩,
    fun u ν i' ↦ hnorm _ _ _, ?_⟩
  rw [isOptimalZCCS_iff_isOptimalTypeIZCCS, InformationTheory.isOptimalTypeIZCCS_def]
  rw [isOptimalZCCS_iff_isOptimalTypeIZCCS, InformationTheory.isOptimalTypeIZCCS_def] at hopt
  have htype : InformationTheory.IsTypeIZCCS (n * p ^ r) (p ^ r) (p ^ r) (n * p ^ r)
      (fun u ↦ Matrix.of fun ν i' ↦
        D ⟨u.val, by rw [hprod]; exact u.isLt⟩ ν ⟨i'.val, by rw [hprod]; exact i'.isLt⟩) := by
    rw [InformationTheory.isTypeIZCCS_def]
    have htype0 := hopt.1
    rw [InformationTheory.isTypeIZCCS_def] at htype0
    have hcorr : ∀ u₁ u₂ : Fin (n * p ^ r), ∀ τ : ℤ,
        InformationTheory.codeCrossCorr
          (Matrix.of fun ν i' ↦
            D ⟨u₁.val, by rw [hprod]; exact u₁.isLt⟩ ν ⟨i'.val, by rw [hprod]; exact i'.isLt⟩)
          (Matrix.of fun ν i' ↦
            D ⟨u₂.val, by rw [hprod]; exact u₂.isLt⟩ ν ⟨i'.val, by rw [hprod]; exact i'.isLt⟩) τ =
        InformationTheory.codeCrossCorr
          (D ⟨u₁.val, by rw [hprod]; exact u₁.isLt⟩)
          (D ⟨u₂.val, by rw [hprod]; exact u₂.isLt⟩) τ := by
      intro u₁ u₂ τ
      simp only [InformationTheory.codeCrossCorr_apply,
        InformationTheory.aperiodicCrossCorr_eq_sum_diffPairs, Matrix.of_apply]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      refine Finset.sum_bij'
        (fun jk _ ↦ (⟨jk.1.val, by rw [hprod]; exact jk.1.isLt⟩,
          ⟨jk.2.val, by rw [hprod]; exact jk.2.isLt⟩))
        (fun jk _ ↦ (⟨jk.1.val, by rw [← hprod]; exact jk.1.isLt⟩,
          ⟨jk.2.val, by rw [← hprod]; exact jk.2.isLt⟩))
        (fun jk hjk ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjk ⊢
          exact hjk)
        (fun jk hjk ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjk ⊢
          exact hjk)
        (fun jk _ ↦ Prod.ext (Fin.ext rfl) (Fin.ext rfl))
        (fun jk _ ↦ Prod.ext (Fin.ext rfl) (Fin.ext rfl))
        (fun jk _ ↦ rfl)
    refine ⟨fun u₁ u₂ ↦ ?_, fun u₁ u₂ τ h1 hlt ↦ ?_⟩
    · rw [hcorr u₁ u₂ 0,
        htype0.1 ⟨u₁.val, by rw [hprod]; exact u₁.isLt⟩
          ⟨u₂.val, by rw [hprod]; exact u₂.isLt⟩]
      have hinj : (⟨u₁.val, by rw [hprod]; exact u₁.isLt⟩ :
          Fin ((∏ m : Fin L, P m) * p ^ r)) =
          ⟨u₂.val, by rw [hprod]; exact u₂.isLt⟩ ↔ u₁ = u₂ := by
        simp [Fin.ext_iff]
      by_cases hu : u₁ = u₂
      · rw [ite_eq_left (hinj.mpr hu), ite_eq_left hu, hprod]
      · have hne : (⟨u₁.val, by rw [hprod]; exact u₁.isLt⟩ :
            Fin ((∏ m : Fin L, P m) * p ^ r)) ≠
            ⟨u₂.val, by rw [hprod]; exact u₂.isLt⟩ := fun h ↦ hu (hinj.mp h)
        rw [ite_eq_right hne, ite_eq_right hu]
    · rw [hcorr u₁ u₂ τ]
      exact htype0.2 ⟨u₁.val, by rw [hprod]; exact u₁.isLt⟩
        ⟨u₂.val, by rw [hprod]; exact u₂.isLt⟩ τ h1 hlt
  refine ⟨htype, ?_⟩
  have hcard := hopt.2
  rwa [hprod] at hcard

end ZCCSTheorem2

/-! ### 3. Repaired Example 2, Boundary Auto-Correlation, and Erratum 2 Disproofs -/

section Example2AndErratum2

/-- Single prime tuple $P = (2)$ of length $L = 1$ in Example 2 (`main.tex:364`). -/
def example2Primes : Fin 1 → ℕ := fun _ ↦ 2

/-- Definitional formula for `example2Primes`. -/
theorem example2Primes_def : example2Primes = fun _ : Fin 1 ↦ 2 := rfl

/-- Primality of each entry in `example2Primes`. -/
theorem example2Primes_prime : ∀ m : Fin 1, (example2Primes m).Prime := by
  intro m
  fin_cases m
  decide

/-- Positivity of each entry in `example2Primes`. -/
theorem example2Primes_pos : ∀ m : Fin 1, 0 < example2Primes m := by
  intro m
  fin_cases m
  decide

/-- The $(18, 9, 18, 9)$-ZCCS code set $T = \{\psi(G^{\mathbf{c}}_k) : 0 \le k \le 8,\,
0 \le c_1 \le 1\}$ of Example 2 (`main.tex:364-368`) over `Example1Field`. -/
noncomputable def example2CodeSet : Fin 18 → Matrix (Fin 9) (Fin 18) ℂ :=
  zccsCodeSet 3 2 1 example2Primes example2Primes_pos example1Alpha

/-- Definitional formula for `example2CodeSet`. -/
theorem example2CodeSet_def :
    example2CodeSet = zccsCodeSet 3 2 1 example2Primes example2Primes_pos example1Alpha := rfl

/-- **Example 2 (Repaired, `arXiv:2402.09757v1`, Section 4)**: with $p_1 = 2$ and $q = 9$ over
`Example1Field`, the code set $T$ forms an optimal aperiodic $(18, 9, 18, 9)$-ZCCS (with code
length $l = 18$ and ZCZ width $z = 9$, repaired from the transposed tuple $(18, 9, 9, 18)$ printed
in `main.tex:367`). -/
theorem example2_optimal_zccs :
    IsOptimalZCCS 18 9 18 9 example2CodeSet :=
  theorem2_optimal_zccs 3 2 1 example1Field_card example2Primes example2Primes_prime
    (isPrimitiveRoot_of_sq_add_self_add_two example1Alpha_spec)

private lemma example2_blockWeight_zero (c : (m : Fin 1) → Fin (example2Primes m))
    (β : Fin (∏ m : Fin 1, example2Primes m)) (hβ : β.val = 0) :
    zccsBlockWeight example2Primes example2Primes_pos c β = 1 := by
  rw [zccsBlockWeight_def, Fin.prod_univ_one]
  have hd : (InformationTheory.mixedRadixDigit example2Primes example2Primes_pos β 0).val = 0 := by
    simp [InformationTheory.mixedRadixDigit_val, hβ]
  rw [hd]
  simp

private lemma example2_blockWeight_one (c : (m : Fin 1) → Fin (example2Primes m))
    (β : Fin (∏ m : Fin 1, example2Primes m)) (hβ : β.val = 1) :
    zccsBlockWeight example2Primes example2Primes_pos c β =
      if (c 0).val = 0 then (1 : ℂ) else -1 := by
  rw [zccsBlockWeight_def, Fin.prod_univ_one]
  have hd : (InformationTheory.mixedRadixDigit example2Primes example2Primes_pos β 0).val = 1 := by
    simp only [InformationTheory.mixedRadixDigit_val, InformationTheory.mixedRadixStride_zero, hβ]
    rfl
  rw [hd]
  have hc : (c 0).val = 0 ∨ (c 0).val = 1 := by
    have hlt := (c 0).isLt
    simp only [example2Primes_def] at hlt
    omega
  rcases hc with h | h
  · rw [ite_eq_left h, h]
    simp
  · have hne : (c 0).val ≠ 0 := by omega
    rw [ite_eq_right hne, h]
    simp only [Nat.cast_one, mul_one]
    rw [← Int.cast_one, InformationTheory.rootOfUnity_intCast (by decide : 0 < example2Primes 0)]
    have harg : (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) /
        ((example2Primes 0 : ℕ) : ℂ)) = Real.pi * Complex.I := by
      simp only [example2Primes_def]
      push_cast
      ring
    rw [harg, Complex.exp_pi_mul_I]

/-- **Figure 3 / Boundary Auto-Correlation Verification (`arXiv:2402.09757v1`, Section 4)**:
for every user $u \in \mathrm{Fin}\,18$ in Example 2, the auto-correlation at shift $\tau = 9$
equals $\pm 81$ (specifically $81$ for $c_1 = 0$ and $-81$ for $c_1 = 1$, hence norm $81 \neq 0$),
confirming that the zero correlation zone has width $z = 9$ rather than $18$. -/
theorem example2_boundary_autocorr (u : Fin 18) :
    (codeSetACCS (example2CodeSet u) (example2CodeSet u) 9 = 81 ∨
      codeSetACCS (example2CodeSet u) (example2CodeSet u) 9 = -81) ∧
    ‖codeSetACCS (example2CodeSet u) (example2CodeSet u) 9‖ = 81 := by
  have hα := isPrimitiveRoot_of_sq_add_self_add_two example1Alpha_spec
  let ck := zccsIndexEquiv (3 ^ 2) 1 (by decide) example2Primes example2Primes_pos u
  change
    (codeSetACCS (zccsCode 3 2 1 example2Primes example2Primes_pos example1Alpha ck.1 ck.2)
        (zccsCode 3 2 1 example2Primes example2Primes_pos example1Alpha ck.1 ck.2) 9 = 81 ∨
      codeSetACCS (zccsCode 3 2 1 example2Primes example2Primes_pos example1Alpha ck.1 ck.2)
        (zccsCode 3 2 1 example2Primes example2Primes_pos example1Alpha ck.1 ck.2) 9 = -81) ∧
    ‖codeSetACCS (zccsCode 3 2 1 example2Primes example2Primes_pos example1Alpha ck.1 ck.2)
        (zccsCode 3 2 1 example2Primes example2Primes_pos example1Alpha ck.1 ck.2) 9‖ = 81
  have hat := codeSetACCS_zccsCode_at_q 3 2 1 example1Field_card
    example2Primes example2Primes_pos hα ck.1 ck.1 ck.2 ck.2
  have h9 : (((3 ^ 2 : ℕ) : ℤ)) = 9 := by decide
  rw [h9, ite_eq_left rfl] at hat
  have hterm : ∀ β : Fin ((∏ m : Fin 1, example2Primes m) - 1),
      zccsBlockWeight example2Primes example2Primes_pos ck.1
        ⟨β.val, Nat.lt_of_lt_pred β.isLt⟩ *
      star (zccsBlockWeight example2Primes example2Primes_pos ck.1
        ⟨β.val + 1, Nat.add_lt_of_lt_sub β.isLt⟩) =
      star (if (ck.1 0).val = 0 then (1 : ℂ) else -1) := by
    intro β
    have hβ0 : β.val = 0 := by
      have hlt := β.isLt
      simp only [example2Primes_def, Fin.prod_univ_one] at hlt
      omega
    rw [example2_blockWeight_zero ck.1 ⟨β.val, Nat.lt_of_lt_pred β.isLt⟩ hβ0,
      example2_blockWeight_one ck.1 ⟨β.val + 1, Nat.add_lt_of_lt_sub β.isLt⟩ (by simp [hβ0]),
      one_mul]
  have hsum :
      (∑ β : Fin ((∏ m : Fin 1, example2Primes m) - 1),
        zccsBlockWeight example2Primes example2Primes_pos ck.1
          ⟨β.val, Nat.lt_of_lt_pred β.isLt⟩ *
        star (zccsBlockWeight example2Primes example2Primes_pos ck.1
          ⟨β.val + 1, Nat.add_lt_of_lt_sub β.isLt⟩)) =
      star (if (ck.1 0).val = 0 then (1 : ℂ) else -1) := by
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hcard1 : (∏ m : Fin 1, example2Primes m) - 1 = 1 := rfl
    rw [hcard1, one_nsmul]
  rw [hat, hsum]
  have h81 : ((((3 ^ 2) * (3 ^ 2) : ℕ) : ℂ)) = 81 := by norm_num
  rw [h81]
  by_cases hc0 : (ck.1 0).val = 0
  · rw [ite_eq_left hc0, star_one, mul_one]
    refine ⟨Or.inl rfl, ?_⟩
    norm_num
  · rw [ite_eq_right hc0]
    have hstar : star (-1 : ℂ) = -1 := by
      change starRingEnd ℂ (-1 : ℂ) = -1
      simp
    rw [hstar, mul_neg_one]
    refine ⟨Or.inr rfl, ?_⟩
    norm_num

/-- **Erratum 2 Disproof (General Theorem 2 Parameters, `arXiv:2402.09757v1`, `main.tex:319`)**:
for any $n \ge 2$ and $q \ge 1$, **no** $(nq, q, q, nq)$-ZCCS can exist, because the repaired
aperiodic set-size bound (`lemma1_repaired`) yields
$n q \le q \lfloor (q + n q - 1) / (n q) \rfloor = q \cdot 1 = q < n q$. -/
theorem erratum_theorem2_impossible {n q : ℕ} (hn : 2 ≤ n) (hq : 1 ≤ q)
    (D : Fin (n * q) → Matrix (Fin q) (Fin q) ℂ) :
    ¬ IsZCCS (n * q) q q (n * q) D := by
  intro hD
  have hnq : 0 < n * q := Nat.mul_pos (by omega) hq
  have hle := lemma1_repaired hq hq hnq hD
  have hqlt : q < n * q := lt_of_lt_of_le (by omega) (Nat.mul_le_mul_right q hn)
  have hltq : q - 1 < n * q := by omega
  have hsub : q + n * q - 1 = (q - 1) + 1 * (n * q) := by omega
  have hdiv : (q + n * q - 1) / (n * q) = 1 := by
    rw [hsub, Nat.add_mul_div_right (q - 1) 1 hnq, Nat.div_eq_of_lt hltq, zero_add]
  rw [hdiv, mul_one] at hle
  omega

/-- **Erratum 2 Disproof (Example 2 Parameters, `arXiv:2402.09757v1`, `main.tex:367`)**:
no $(18, 9, 9, 18)$-ZCCS exists. -/
theorem erratum_example2_impossible :
    ¬ ∃ D : Fin 18 → Matrix (Fin 9) (Fin 9) ℂ, IsZCCS 18 9 9 18 D := by
  rintro ⟨D, hD⟩
  exact erratum_theorem2_impossible (n := 2) (q := 9) (by decide) (by decide) D hD

/-- Furthermore, the actual length-$18$ sequence set `example2CodeSet` of Example 2 does not
have ZCZ width $18$, since its auto-correlation at shift $\tau = 9 < 18$ has norm $81 \neq 0$. -/
theorem erratum_example2_seq_not_zcz18 :
    ¬ IsZCCS 18 9 18 18 example2CodeSet := by
  intro hD
  have h0 := hD.2 0 0 9 (by decide) (by decide)
  have hnorm := (example2_boundary_autocorr 0).2
  rw [h0, norm_zero] at hnorm
  norm_num at hnorm

end Example2AndErratum2

/-! ### 4. Remark 1 Special-Case Parameter Families -/

section Remark1

/-- **Remark 1 (`arXiv:2402.09757v1`, `main.tex:399-401`, first special case)**: choosing
$L = 1$, $p = 2$, and $P_0 = 3$ yields an optimal $(3 \cdot 2^r, 2^r, 3 \cdot 2^r, 2^r)$-ZCCS
for every $r \ge 1$. -/
theorem remark1_three_mul_two_pow (r : ℕ) (hr : 1 ≤ r) :
    ∃ D : Fin (3 * 2 ^ r) → Matrix (Fin (2 ^ r)) (Fin (3 * 2 ^ r)) ℂ,
      (∀ u ν i', ‖D u ν i'‖ = 1) ∧
      IsOptimalZCCS (3 * 2 ^ r) (2 ^ r) (3 * 2 ^ r) (2 ^ r) D :=
  theorem2_exists_optimal_zccs_of_pos 2 r hr (by decide)

/-- **Remark 1 (`arXiv:2402.09757v1`, `main.tex:399-401`, second special case)**: choosing $p = 2$
and any prime tuple $P_0, \dots, P_{L-1}$ yields an optimal
$((\prod_{m = 0}^{L - 1} P_m) 2^r, 2^r, (\prod_{m = 0}^{L - 1} P_m) 2^r, 2^r)$-ZCCS for every
$r \ge 1$. -/
theorem remark1_prod_primes_mul_two_pow {L : ℕ} (P : Fin L → ℕ) (hP : ∀ m : Fin L, (P m).Prime)
    (r : ℕ) (hr : 1 ≤ r) :
    ∃ D : Fin ((∏ m : Fin L, P m) * 2 ^ r) →
        Matrix (Fin (2 ^ r)) (Fin ((∏ m : Fin L, P m) * 2 ^ r)) ℂ,
      (∀ u ν i', ‖D u ν i'‖ = 1) ∧
      IsOptimalZCCS ((∏ m : Fin L, P m) * 2 ^ r) (2 ^ r) ((∏ m : Fin L, P m) * 2 ^ r) (2 ^ r) D :=
  theorem2_exists_optimal_zccs 2 r L hr P hP

/-- **Remark 1 (`arXiv:2402.09757v1`, `main.tex:399-401`, general $R \cdot 2^r$ family)**:
for any positive integer $R \ge 1$ and $r \ge 1$, there exists an optimal
$(R \cdot 2^r, 2^r, R \cdot 2^r, 2^r)$-ZCCS. -/
theorem remark1_pos_mul_two_pow {R : ℕ} (hR : 1 ≤ R) (r : ℕ) (hr : 1 ≤ r) :
    ∃ D : Fin (R * 2 ^ r) → Matrix (Fin (2 ^ r)) (Fin (R * 2 ^ r)) ℂ,
      (∀ u ν i', ‖D u ν i'‖ = 1) ∧
      IsOptimalZCCS (R * 2 ^ r) (2 ^ r) (R * 2 ^ r) (2 ^ r) D :=
  theorem2_exists_optimal_zccs_of_pos 2 r hr hR

end Remark1

end Papers.arxiv_2402_09757
