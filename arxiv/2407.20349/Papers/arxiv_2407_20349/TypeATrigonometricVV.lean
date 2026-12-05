module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha Feigin, Leo Kaminski, Ian A. B.
   Strachan, "Legendre transforms for type $A_{n}$ and $B_{n}$ $\vee$-systems",
   arXiv:2407.20349v1, https://arxiv.org/abs/2407.20349, DOI:
   https://doi.org/10.1088/1751-8121/ad8cb3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_20349.CothAndThirdDeriv

/-!
# Type $A_n$ Trigonometric WDVV Product Identities (Lemmas 4.5--4.6)

Formalization of the second part of Section 4 (`\label{sn.Antrig}`, Lemmas 4.5--4.6) of
Feigin--Kaminski--Strachan (`arXiv:2407.20349v1`):
* the scalar rank-one inverse metric coefficient `anTrigKappa` and trigonometric block product
  `anTrigLambda`;
* Lemma 4.5 (`anTrig_FBF_antisymm`) reducing
  $(F_i \eta^{-1} F_j - F_j \eta^{-1} F_i)_{rs}$ to $\lambda_{[ij]rs}$ and Kronecker-delta terms,
  together with the unscaled identity `anTrig_F_invQ_F_antisymm`;
* the unscaled antisymmetric $V Q^{-1} V$ identity `anTrig_V_invQ_V_antisymm` (valid without
  assuming $b M + c \neq 0$) via splitting into quadratic, linear, and constant parts in
  `anTrigBeta`;
* Lemma 4.6 (`anTrigLambda_antisymm`) evaluating $\lambda_{[ij]rs}$.

## Main declarations

* `Papers.arxiv_2407_20349.anTrigKappa`, `Papers.arxiv_2407_20349.anTrigKappa_def`
* `Papers.arxiv_2407_20349.anTrigLambda`, `Papers.arxiv_2407_20349.anTrigLambda_def`
* `Papers.arxiv_2407_20349.anTrig_F_invQ_F_antisymm`
* `Papers.arxiv_2407_20349.anTrig_FBF_antisymm` (Lemma 4.5)
* `Papers.arxiv_2407_20349.anTrig_V_invQ_V_antisymm`
* `Papers.arxiv_2407_20349.anTrigLambda_antisymm` (Lemma 4.6)

## Source correspondence

Corresponds to `main.tex` Section 4:
`\eqref{eqn: An trig FBF}`, Lemma 4.5, `\eqref{eqn.Antrig.VVdef}`,
and Lemma 4.6.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2407_20349

/-! ### Definitions of $\kappa$ and $\lambda_{ijrs}$ -/

section AnTrigKappaLambda

variable {n : ℕ}

/-- Scalar rank-one term $\kappa = -\frac{a M + 2 b}{(a M^2 + 3 b M + c)(b M + c)}$ in
$\eta^{-1}$. -/
noncomputable def anTrigKappa (a b c M : ℂ) : ℂ :=
  -(a * M + 2 * b) / ((a * M ^ 2 + 3 * b * M + c) * (b * M + c))

/-- Definitional unfolding of `anTrigKappa`. -/
theorem anTrigKappa_def (a b c M : ℂ) :
    anTrigKappa a b c M = -(a * M + 2 * b) / ((a * M ^ 2 + 3 * b * M + c) * (b * M + c)) := by
  rfl

/-- Trigonometric contraction $\lambda_{ijrs} = \frac{1}{b M + c} \sum_{k=1}^n \frac{1}{m_k}
(V_i)_{rk} (V_j)_{ks}$ (`\eqref{eqn.Antrig.VVdef}`). -/
noncomputable def anTrigLambda (b c : ℂ) (m y : Fin n → ℂ) (i j r s : Fin n) : ℂ :=
  (1 / (b * anTrigParamSum m + c)) *
    ∑ k : Fin n, (1 / m k) * anTrigV b c m y i r k * anTrigV b c m y j k s

/-- Definitional unfolding of `anTrigLambda`. -/
theorem anTrigLambda_def (b c : ℂ) (m y : Fin n → ℂ) (i j r s : Fin n) :
    anTrigLambda b c m y i j r s =
      (1 / (b * anTrigParamSum m + c)) *
        ∑ k : Fin n, (1 / m k) * anTrigV b c m y i r k * anTrigV b c m y j k s := by
  rfl

end AnTrigKappaLambda

/-! ### Reduction of $(F_i \eta^{-1} F_j - F_j \eta^{-1} F_i)_{rs}$ (Lemma 4.5) -/

section AnTrigFBF

variable {n : ℕ}

/-- Unscaled antisymmetric $F_i Q^{-1} F_j$ reduction, valid without assuming $b M + c \neq 0$. -/
theorem anTrig_F_invQ_F_antisymm (a b c : ℂ) {m y : Fin n → ℂ} (hm : ∀ k, m k ≠ 0)
    (hy : y ∈ anTrigDomain n) (i j r s : Fin n) :
    ∑ k : Fin n, (1 / m k) *
        (thirdDerivMatrix (anTrigPotential a b c m) i y r k *
          thirdDerivMatrix (anTrigPotential a b c m) j y k s -
        thirdDerivMatrix (anTrigPotential a b c m) j y r k *
          thirdDerivMatrix (anTrigPotential a b c m) i y k s) =
      ∑ k : Fin n, (1 / m k) *
          (anTrigV b c m y i r k * anTrigV b c m y j k s -
            anTrigV b c m y j r k * anTrigV b c m y i k s) +
        a * (b * anTrigParamSum m + c) * m r * m s *
          (m j * ((if i = r then 1 else 0) - (if i = s then 1 else 0)) +
            m i * ((if j = s then 1 else 0) - (if j = r then 1 else 0))) := by
  have hF : ∀ u p q : Fin n,
      thirdDerivMatrix (anTrigPotential a b c m) u y p q =
        anTrigW a m u p q + anTrigV b c m y u p q := fun u p q ↦ by
    rw [thirdDerivMatrix_apply, thirdPartial_anTrigPotential hy]
  simp_rw [hF]
  have hsplit : ∀ u v : Fin n,
      (∑ k : Fin n, (1 / m k) *
        ((anTrigW a m u r k + anTrigV b c m y u r k) *
          (anTrigW a m v k s + anTrigV b c m y v k s))) =
      a ^ 2 * m u * m r * m v * m s * anTrigParamSum m +
        (a * m u * m r *
          (2 * b * m v * m s + if v = s then (b * anTrigParamSum m + c) * m v else 0)) +
        (a * m v * m s *
          (2 * b * m u * m r + if u = r then (b * anTrigParamSum m + c) * m u else 0)) +
        ∑ k : Fin n, (1 / m k) * anTrigV b c m y u r k * anTrigV b c m y v k s := fun u v ↦ by
    have hWW : ∑ k : Fin n, (1 / m k) * (anTrigW a m u r k * anTrigW a m v k s) =
        a ^ 2 * m u * m r * m v * m s * anTrigParamSum m := by
      have ht : ∀ k : Fin n,
          (1 / m k) * (anTrigW a m u r k * anTrigW a m v k s) =
            (a ^ 2 * m u * m r * m v * m s) * m k := fun k ↦ by
        simp only [anTrigW_def]
        have hk : m k ≠ 0 := hm k
        field_simp [hk]
      simp_rw [ht, ← Finset.mul_sum, anTrigParamSum_def]
    have hWV : ∑ k : Fin n, (1 / m k) * (anTrigW a m u r k * anTrigV b c m y v k s) =
        a * m u * m r *
          (2 * b * m v * m s + if v = s then (b * anTrigParamSum m + c) * m v else 0) := by
      have ht : ∀ k : Fin n,
          (1 / m k) * (anTrigW a m u r k * anTrigV b c m y v k s) =
            (a * m u * m r) * anTrigV b c m y k v s := fun k ↦ by
        rw [anTrigW_def, anTrigV_symm_fst_snd b c m y v k s]
        have hk : m k ≠ 0 := hm k
        field_simp [hk]
      simp_rw [ht, ← Finset.mul_sum, sum_anTrigV_eq]
    have hVW : ∑ k : Fin n, (1 / m k) * (anTrigV b c m y u r k * anTrigW a m v k s) =
        a * m v * m s *
          (2 * b * m u * m r + if u = r then (b * anTrigParamSum m + c) * m u else 0) := by
      have ht : ∀ k : Fin n,
          (1 / m k) * (anTrigV b c m y u r k * anTrigW a m v k s) =
            (a * m v * m s) * anTrigV b c m y k u r := fun k ↦ by
        rw [anTrigW_def, anTrigV_symm_fst_thd b c m y u r k, anTrigV_symm_snd_thd b c m y k r u]
        have hk : m k ≠ 0 := hm k
        field_simp [hk]
      simp_rw [ht, ← Finset.mul_sum, sum_anTrigV_eq]
    have hexp : ∀ k : Fin n,
        (1 / m k) *
          ((anTrigW a m u r k + anTrigV b c m y u r k) *
            (anTrigW a m v k s + anTrigV b c m y v k s)) =
        (1 / m k) * (anTrigW a m u r k * anTrigW a m v k s) +
          (1 / m k) * (anTrigW a m u r k * anTrigV b c m y v k s) +
          (1 / m k) * (anTrigV b c m y u r k * anTrigW a m v k s) +
          (1 / m k) * anTrigV b c m y u r k * anTrigV b c m y v k s := fun k ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, hWW, hWV, hVW]
  have hsub : ∀ f g : Fin n → ℂ,
      (∑ k : Fin n, (1 / m k) * (f k - g k)) =
        (∑ k : Fin n, (1 / m k) * f k) - ∑ k : Fin n, (1 / m k) * g k := fun f g ↦ by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hsub, hsplit i j, hsplit j i]
  have hV_sub : (∑ k : Fin n, (1 / m k) * anTrigV b c m y i r k * anTrigV b c m y j k s) -
      ∑ k : Fin n, (1 / m k) * anTrigV b c m y j r k * anTrigV b c m y i k s =
      ∑ k : Fin n, (1 / m k) *
        (anTrigV b c m y i r k * anTrigV b c m y j k s -
          anTrigV b c m y j r k * anTrigV b c m y i k s) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hpoly :
      (a ^ 2 * m i * m r * m j * m s * anTrigParamSum m +
        a * m i * m r *
          (2 * b * m j * m s + if j = s then (b * anTrigParamSum m + c) * m j else 0) +
        a * m j * m s *
          (2 * b * m i * m r + if i = r then (b * anTrigParamSum m + c) * m i else 0)) -
      (a ^ 2 * m j * m r * m i * m s * anTrigParamSum m +
        a * m j * m r *
          (2 * b * m i * m s + if i = s then (b * anTrigParamSum m + c) * m i else 0) +
        a * m i * m s *
          (2 * b * m j * m r + if j = r then (b * anTrigParamSum m + c) * m j else 0)) =
      a * (b * anTrigParamSum m + c) * m r * m s *
        (m j * ((if i = r then 1 else 0) - (if i = s then 1 else 0)) +
          m i * ((if j = s then 1 else 0) - (if j = r then 1 else 0))) := by
    let δ : Fin n → Fin n → ℂ := fun u v ↦ if u = v then 1 else 0
    have hmδ : ∀ u v : Fin n,
        (if u = v then (b * anTrigParamSum m + c) * m u else 0) =
          (b * anTrigParamSum m + c) * m v * δ u v := fun u v ↦ by
      by_cases h : u = v <;> simp [δ, h]
    rw [hmδ j s, hmδ i r, hmδ i s, hmδ j r]
    change _ = a * (b * anTrigParamSum m + c) * m r * m s *
      (m j * (δ i r - δ i s) + m i * (δ j s - δ j r))
    ring
  linear_combination hV_sub + hpoly

/-- **Lemma 4.5**: expansion of
$(F_i \eta^{-1} F_j - F_j \eta^{-1} F_i)_{rs}$ in terms of $\lambda_{[ij]rs}$ and Kronecker
deltas. -/
theorem anTrig_FBF_antisymm {a b c : ℂ} {m y : Fin n → ℂ} (hm : ∀ k, m k ≠ 0)
    (hy : y ∈ anTrigDomain n) (h1 : b * anTrigParamSum m + c ≠ 0)
    (h2 : a * anTrigParamSum m ^ 2 + 3 * b * anTrigParamSum m + c ≠ 0) (i j r s : Fin n) :
    (thirdDerivMatrix (anTrigPotential a b c m) i y * (anTrigEta a b c m)⁻¹ *
        thirdDerivMatrix (anTrigPotential a b c m) j y) r s -
      (thirdDerivMatrix (anTrigPotential a b c m) j y * (anTrigEta a b c m)⁻¹ *
        thirdDerivMatrix (anTrigPotential a b c m) i y) r s =
      (anTrigLambda b c m y i j r s - anTrigLambda b c m y j i r s) +
        anTrigKappa a b c (anTrigParamSum m) * (b * anTrigParamSum m + c) ^ 2 * m r * m s *
          ((if i = r ∧ j = s then 1 else 0) - (if j = r ∧ i = s then 1 else 0)) +
        (anTrigKappa a b c (anTrigParamSum m) * (a * anTrigParamSum m + 2 * b) *
            (b * anTrigParamSum m + c) + a) * m r * m s *
          (m j * ((if i = r then 1 else 0) - (if i = s then 1 else 0)) +
            m i * ((if j = s then 1 else 0) - (if j = r then 1 else 0))) := by
  rw [anTrigEta_inv_eq hm h1 h2]
  have hsum_left : ∀ u p : Fin n,
      (∑ k : Fin n, thirdDerivMatrix (anTrigPotential a b c m) u y p k) =
        anTrigEta a b c m p u := fun u p ↦ by
    have hF : ∀ k : Fin n, thirdDerivMatrix (anTrigPotential a b c m) u y p k =
        anTrigW a m k p u + anTrigV b c m y k p u := fun k ↦ by
      rw [thirdDerivMatrix_apply, thirdPartial_anTrigPotential hy,
        anTrigW_symm_fst_thd, anTrigV_symm_fst_thd]
    simp_rw [hF, Finset.sum_add_distrib, sum_anTrigW_eq, sum_anTrigV_eq, anTrigEta_apply]
    ring
  have hsum_right : ∀ v q : Fin n,
      (∑ l : Fin n, thirdDerivMatrix (anTrigPotential a b c m) v y l q) =
        anTrigEta a b c m v q := fun v q ↦ by
    have hF : ∀ l : Fin n, thirdDerivMatrix (anTrigPotential a b c m) v y l q =
        anTrigW a m l v q + anTrigV b c m y l v q := fun l ↦ by
      rw [thirdDerivMatrix_apply, thirdPartial_anTrigPotential hy,
        anTrigW_symm_fst_snd, anTrigV_symm_fst_snd]
    simp_rw [hF, Finset.sum_add_distrib, sum_anTrigW_eq, sum_anTrigV_eq, anTrigEta_apply]
    ring
  have hprod : ∀ u v : Fin n,
      (thirdDerivMatrix (anTrigPotential a b c m) u y * anTrigInvEta a b c m *
        thirdDerivMatrix (anTrigPotential a b c m) v y) r s =
      anTrigKappa a b c (anTrigParamSum m) * anTrigEta a b c m r u * anTrigEta a b c m v s +
        (1 / (b * anTrigParamSum m + c)) *
          ∑ k : Fin n, (1 / m k) *
            thirdDerivMatrix (anTrigPotential a b c m) u y r k *
            thirdDerivMatrix (anTrigPotential a b c m) v y k s := fun u v ↦ by
    rw [Matrix.mul_apply]
    have hrow : ∀ k : Fin n,
        (thirdDerivMatrix (anTrigPotential a b c m) u y * anTrigInvEta a b c m) r k =
          anTrigKappa a b c (anTrigParamSum m) * anTrigEta a b c m r u +
            (1 / (b * anTrigParamSum m + c)) * (1 / m k) *
              thirdDerivMatrix (anTrigPotential a b c m) u y r k := fun k ↦ by
      rw [Matrix.mul_apply]
      have hinv : ∀ l : Fin n, anTrigInvEta a b c m l k =
          anTrigKappa a b c (anTrigParamSum m) +
            if l = k then 1 / ((b * anTrigParamSum m + c) * m k) else 0 := fun l ↦ by
        simp only [anTrigInvEta_apply, anTrigKappa_def]
        by_cases hlk : l = k
        · subst hlk; simp only [↓reduceIte]; ring
        · simp only [hlk, ↓reduceIte]; ring
      have hterm : ∀ l : Fin n,
          thirdDerivMatrix (anTrigPotential a b c m) u y r l * anTrigInvEta a b c m l k =
            anTrigKappa a b c (anTrigParamSum m) *
              thirdDerivMatrix (anTrigPotential a b c m) u y r l +
            if l = k then
              (1 / (b * anTrigParamSum m + c)) * (1 / m k) *
                thirdDerivMatrix (anTrigPotential a b c m) u y r k
            else 0 := fun l ↦ by
        rw [hinv l, mul_add]
        by_cases hlk : l = k
        · subst hlk; simp only [↓reduceIte, one_div, mul_inv]; ring
        · simp only [hlk, ↓reduceIte, mul_zero]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_left u r, Finset.sum_ite_eq',
        Finset.mem_univ]
      simp only [↓reduceIte]
    have hsum1 :
        (∑ k : Fin n,
          (anTrigKappa a b c (anTrigParamSum m) * anTrigEta a b c m r u) *
            thirdDerivMatrix (anTrigPotential a b c m) v y k s) =
        anTrigKappa a b c (anTrigParamSum m) * anTrigEta a b c m r u *
          anTrigEta a b c m v s := by
      rw [← Finset.mul_sum, hsum_right v s, mul_assoc]
    simp_rw [hrow, add_mul, Finset.sum_add_distrib]
    rw [hsum1, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hprod i j, hprod j i]
  have hQ := anTrig_F_invQ_F_antisymm a b c hm hy i j r s
  have hF_diff : (1 / (b * anTrigParamSum m + c)) *
      (∑ k : Fin n, (1 / m k) *
        thirdDerivMatrix (anTrigPotential a b c m) i y r k *
        thirdDerivMatrix (anTrigPotential a b c m) j y k s) -
      (1 / (b * anTrigParamSum m + c)) *
      (∑ k : Fin n, (1 / m k) *
        thirdDerivMatrix (anTrigPotential a b c m) j y r k *
        thirdDerivMatrix (anTrigPotential a b c m) i y k s) =
      (anTrigLambda b c m y i j r s - anTrigLambda b c m y j i r s) +
        a * m r * m s *
          (m j * ((if i = r then 1 else 0) - (if i = s then 1 else 0)) +
            m i * ((if j = s then 1 else 0) - (if j = r then 1 else 0))) := by
    have hcomb : (1 / (b * anTrigParamSum m + c)) *
        (∑ k : Fin n, (1 / m k) *
          thirdDerivMatrix (anTrigPotential a b c m) i y r k *
          thirdDerivMatrix (anTrigPotential a b c m) j y k s) -
        (1 / (b * anTrigParamSum m + c)) *
        (∑ k : Fin n, (1 / m k) *
          thirdDerivMatrix (anTrigPotential a b c m) j y r k *
          thirdDerivMatrix (anTrigPotential a b c m) i y k s) =
        (1 / (b * anTrigParamSum m + c)) *
          ∑ k : Fin n, (1 / m k) *
            (thirdDerivMatrix (anTrigPotential a b c m) i y r k *
              thirdDerivMatrix (anTrigPotential a b c m) j y k s -
            thirdDerivMatrix (anTrigPotential a b c m) j y r k *
              thirdDerivMatrix (anTrigPotential a b c m) i y k s) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hlam : anTrigLambda b c m y i j r s - anTrigLambda b c m y j i r s =
        (1 / (b * anTrigParamSum m + c)) *
          ∑ k : Fin n, (1 / m k) *
            (anTrigV b c m y i r k * anTrigV b c m y j k s -
              anTrigV b c m y j r k * anTrigV b c m y i k s) := by
      simp only [anTrigLambda_def, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hcomb, hQ, mul_add, hlam]
    congr 1
    field_simp [h1]
  have hBB : anTrigKappa a b c (anTrigParamSum m) * anTrigEta a b c m r i *
        anTrigEta a b c m j s -
      anTrigKappa a b c (anTrigParamSum m) * anTrigEta a b c m r j *
        anTrigEta a b c m i s =
      anTrigKappa a b c (anTrigParamSum m) * (b * anTrigParamSum m + c) ^ 2 * m r * m s *
        ((if i = r ∧ j = s then 1 else 0) - (if j = r ∧ i = s then 1 else 0)) +
      anTrigKappa a b c (anTrigParamSum m) * (a * anTrigParamSum m + 2 * b) *
        (b * anTrigParamSum m + c) * m r * m s *
        (m j * ((if i = r then 1 else 0) - (if i = s then 1 else 0)) +
          m i * ((if j = s then 1 else 0) - (if j = r then 1 else 0))) := by
    let δ : Fin n → Fin n → ℂ := fun u v ↦ if u = v then 1 else 0
    have hetaL : ∀ u p : Fin n, anTrigEta a b c m u p =
        (b * anTrigParamSum m + c) * m u * δ p u +
          (a * anTrigParamSum m + 2 * b) * m u * m p := fun u p ↦ by
      simp only [anTrigEta_apply, δ]
      by_cases h : u = p
      · subst h; simp only [↓reduceIte]; ring
      · have hp : p ≠ u := Ne.symm h
        simp only [h, hp, ↓reduceIte]; ring
    have hetaR : ∀ u p : Fin n, anTrigEta a b c m u p =
        (b * anTrigParamSum m + c) * m p * δ u p +
          (a * anTrigParamSum m + 2 * b) * m u * m p := fun u p ↦ by
      simp only [anTrigEta_apply, δ]
      by_cases h : u = p
      · subst h; simp only [↓reduceIte]; ring
      · simp only [h, ↓reduceIte]; ring
    have hand : ∀ u p v q : Fin n,
        (if u = p ∧ v = q then (1 : ℂ) else 0) = δ u p * δ v q := fun u p v q ↦ by
      by_cases h1 : u = p <;> by_cases h2 : v = q <;> simp [δ, h1, h2]
    rw [hetaL r i, hetaR j s, hetaL r j, hetaR i s, hand i r j s, hand j r i s]
    change _ = anTrigKappa a b c (anTrigParamSum m) * (b * anTrigParamSum m + c) ^ 2 *
        m r * m s * (δ i r * δ j s - δ j r * δ i s) +
      anTrigKappa a b c (anTrigParamSum m) * (a * anTrigParamSum m + 2 * b) *
        (b * anTrigParamSum m + c) * m r * m s *
        (m j * (δ i r - δ i s) + m i * (δ j s - δ j r))
    ring
  linear_combination hF_diff + hBB

end AnTrigFBF

/-! ### Unscaled $V Q^{-1} V$ Identity and $\lambda_{[ij]rs}$ (Lemma 4.6) -/

section AnTrigVV

variable {n : ℕ}

private noncomputable def vBeta (m y : Fin n → ℂ) (k i r : Fin n) : ℂ :=
  (if k = i ∧ i = r then ∑ q : Fin n, m q * anTrigBeta y k q else 0) +
    (if k = i then m r * anTrigBeta y r k else 0) +
    (if k = r then m i * anTrigBeta y i k else 0) +
    (if i = r then m i * anTrigBeta y k i else 0)

private def vConst (b c : ℂ) (m : Fin n → ℂ) (k i r : Fin n) : ℂ :=
  (if k = i ∧ i = r then c else 0) +
    (if k = i then b * m r else 0) +
    (if k = r then b * m i else 0) +
    (if i = r then b * m i else 0)

private lemma anTrigV_eq_mul_vBeta_add_vConst (b c : ℂ) (m y : Fin n → ℂ) (k i r : Fin n) :
    anTrigV b c m y k i r = m k * (vBeta m y k i r + vConst b c m k i r) := by
  simp only [anTrigV_def, vBeta, vConst]
  by_cases hki : k = i <;> by_cases hkr : k = r <;> by_cases hir : i = r <;>
    simp_all [eq_comm] <;> ring

private lemma sum_mul_vBeta_eq_zero (m y : Fin n → ℂ) (i r : Fin n) :
    ∑ k : Fin n, m k * vBeta m y k i r = 0 := by
  simp only [vBeta, mul_add, Finset.sum_add_distrib]
  have h1 : (∑ k : Fin n, m k * if k = i ∧ i = r then ∑ q, m q * anTrigBeta y k q else 0) =
      if i = r then m i * ∑ q : Fin n, m q * anTrigBeta y i q else 0 := by
    have hpt : ∀ k : Fin n,
        m k * (if k = i ∧ i = r then ∑ q, m q * anTrigBeta y k q else 0) =
          if k = i then (if i = r then m i * ∑ q, m q * anTrigBeta y i q else 0) else 0 :=
      fun k ↦ by by_cases hki : k = i <;> by_cases hir : i = r <;> simp_all
    simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h2 : (∑ k : Fin n, m k * if k = i then m r * anTrigBeta y r k else 0) =
      m i * m r * anTrigBeta y r i := by
    have hpt : ∀ k : Fin n, m k * (if k = i then m r * anTrigBeta y r k else 0) =
        if k = i then m i * m r * anTrigBeta y r i else 0 := fun k ↦ by
      by_cases hki : k = i <;> simp [hki]; ring
    simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h3 : (∑ k : Fin n, m k * if k = r then m i * anTrigBeta y i k else 0) =
      m r * m i * anTrigBeta y i r := by
    have hpt : ∀ k : Fin n, m k * (if k = r then m i * anTrigBeta y i k else 0) =
        if k = r then m r * m i * anTrigBeta y i r else 0 := fun k ↦ by
      by_cases hkr : k = r <;> simp [hkr]; ring
    simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h4 : (∑ k : Fin n, m k * if i = r then m i * anTrigBeta y k i else 0) =
      if i = r then m i * ∑ k : Fin n, m k * anTrigBeta y k i else 0 := by
    by_cases hir : i = r
    · simp only [hir, ↓reduceIte, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    · simp [hir]
  rw [h1, h2, h3, h4, anTrigBeta_swap y r i]
  by_cases hir : i = r
  · simp only [hir, ↓reduceIte]
    have hsum0 : (∑ q : Fin n, m q * anTrigBeta y r q) +
        ∑ k : Fin n, m k * anTrigBeta y k r = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [anTrigBeta_swap y k r]; ring
    linear_combination m r * hsum0
  · simp only [hir, ↓reduceIte]; ring

private lemma sum_mul_vConst_eq (b c : ℂ) (m : Fin n → ℂ) (i r : Fin n) :
    ∑ k : Fin n, m k * vConst b c m k i r =
      2 * b * m i * m r + if i = r then (b * anTrigParamSum m + c) * m i else 0 := by
  have heq : ∑ k : Fin n, anTrigV b c m (fun _ ↦ 0) k i r =
      ∑ k : Fin n, m k * vConst b c m k i r := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [anTrigV_eq_mul_vBeta_add_vConst]
    have hb0 : ∀ p q : Fin n, anTrigBeta (fun _ : Fin n ↦ (0 : ℂ)) p q = 0 := fun p q ↦ by
      by_cases hpq : p = q
      · simp [hpq]
      · simp [anTrigBeta_of_ne, hpq, Complex.coth_def]
    simp [vBeta, hb0]
  rw [← heq, sum_anTrigV_eq]

private noncomputable def quadA (m y : Fin n → ℂ) (i j r s : Fin n) : ℂ :=
  ∑ k : Fin n, m k * vBeta m y k i r * vBeta m y k j s

private noncomputable def linB (b c : ℂ) (m y : Fin n → ℂ) (i j r s : Fin n) : ℂ :=
  ∑ k : Fin n, m k * (vBeta m y k i r * vConst b c m k j s + vBeta m y k j s * vConst b c m k i r)

private def constC (b c : ℂ) (m : Fin n → ℂ) (i j r s : Fin n) : ℂ :=
  ∑ k : Fin n, m k * vConst b c m k i r * vConst b c m k j s

private lemma vInvQ_split (b c : ℂ) {m y : Fin n → ℂ} (hm : ∀ k, m k ≠ 0) (i j r s : Fin n) :
    ∑ k : Fin n, (1 / m k) * anTrigV b c m y i r k * anTrigV b c m y j k s =
      quadA m y i j r s + linB b c m y i j r s + constC b c m i j r s := by
  have hterm : ∀ k : Fin n,
      (1 / m k) * anTrigV b c m y i r k * anTrigV b c m y j k s =
        m k * vBeta m y k i r * vBeta m y k j s +
          m k * (vBeta m y k i r * vConst b c m k j s +
            vBeta m y k j s * vConst b c m k i r) +
          m k * vConst b c m k i r * vConst b c m k j s := fun k ↦ by
    rw [anTrigV_symm_fst_thd b c m y i r k, anTrigV_symm_snd_thd b c m y k r i,
      anTrigV_symm_fst_snd b c m y j k s, anTrigV_eq_mul_vBeta_add_vConst,
      anTrigV_eq_mul_vBeta_add_vConst]
    have hk : m k ≠ 0 := hm k
    field_simp [hk]; ring
  simp_rw [hterm, Finset.sum_add_distrib, quadA, linB, constC]

private noncomputable def tildeA1 (m y : Fin n → ℂ) (i j r s : Fin n) : ℂ :=
  if i = r ∧ j = s then
    m i * m j * ∑ q : Fin n, m q *
      (anTrigBeta y i j * anTrigBeta y i q +
        anTrigBeta y i j * anTrigBeta y q j +
        anTrigBeta y i q * anTrigBeta y j q)
  else 0

private noncomputable def tildeA2 (m y : Fin n → ℂ) (i j r s : Fin n) : ℂ :=
  if j = r then
    m i * m j * m s *
      (anTrigBeta y i j * anTrigBeta y s j +
        anTrigBeta y i j * anTrigBeta y i s +
        anTrigBeta y i s * anTrigBeta y j s)
  else 0

private lemma quadA_antisymm_eq_tilde (m y : Fin n → ℂ) (i j r s : Fin n) :
    quadA m y i j r s - quadA m y j i r s =
      (tildeA1 m y i j r s - tildeA1 m y j i r s) +
        (tildeA2 m y i j r s - tildeA2 m y j i r s) -
        (tildeA2 m y i j s r - tildeA2 m y j i s r) := by
  let S : Fin n → ℂ := fun k ↦ ∑ q : Fin n, m q * anTrigBeta y k q
  let b1 : Fin n → Fin n → Fin n → ℂ := fun k u p ↦ if k = u ∧ u = p then S k else 0
  let b2 : Fin n → Fin n → Fin n → ℂ := fun k u p ↦ if k = u then m p * anTrigBeta y p k else 0
  let b3 : Fin n → Fin n → Fin n → ℂ := fun k u p ↦ if k = p then m u * anTrigBeta y u k else 0
  let b4 : Fin n → Fin n → Fin n → ℂ := fun k u p ↦ if u = p then m u * anTrigBeta y k u else 0
  have hb : ∀ k u p : Fin n, vBeta m y k u p = b1 k u p + b2 k u p + b3 k u p + b4 k u p :=
    fun _ _ _ ↦ rfl
  let T : (Fin n → Fin n → Fin n → ℂ) → (Fin n → Fin n → Fin n → ℂ) →
      Fin n → Fin n → Fin n → Fin n → ℂ :=
    fun f g u v p q ↦ ∑ k : Fin n, m k * f k u p * g k v q
  have hquad : ∀ u v p q : Fin n, quadA m y u v p q =
      T b1 b1 u v p q + T b1 b2 u v p q + T b2 b1 u v p q + T b2 b2 u v p q +
        (T b1 b3 u v p q + T b3 b1 u v p q) + T b3 b3 u v p q +
        (T b1 b4 u v p q + T b4 b1 u v p q + T b4 b4 u v p q) +
        (T b3 b2 u v p q + T b4 b2 u v p q + T b4 b3 u v p q) +
        (T b2 b3 u v p q + T b2 b4 u v p q + T b3 b4 u v p q) := fun u v p q ↦ by
    have hpt : ∀ k : Fin n, m k * vBeta m y k u p * vBeta m y k v q =
        m k * b1 k u p * b1 k v q + m k * b1 k u p * b2 k v q +
          m k * b2 k u p * b1 k v q + m k * b2 k u p * b2 k v q +
          (m k * b1 k u p * b3 k v q + m k * b3 k u p * b1 k v q) +
          m k * b3 k u p * b3 k v q +
          (m k * b1 k u p * b4 k v q + m k * b4 k u p * b1 k v q + m k * b4 k u p * b4 k v q) +
          (m k * b3 k u p * b2 k v q + m k * b4 k u p * b2 k v q + m k * b4 k u p * b3 k v q) +
          (m k * b2 k u p * b3 k v q + m k * b2 k u p * b4 k v q + m k * b3 k u p * b4 k v q) :=
      fun k ↦ by rw [hb k u p, hb k v q]; ring
    simp only [quadA, hpt, Finset.sum_add_distrib, T]
  have h11 : T b1 b1 i j r s = T b1 b1 j i r s := by
    dsimp only [T, b1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hki : k = i <;> by_cases hkj : k = j
    · have hij : i = j := hki.symm.trans hkj; subst hij; rfl
    · simp [hkj]
    · simp [hki]
    · simp [hki]
  have h12 : T b1 b2 i j r s = T b1 b2 j i r s := by
    dsimp only [T, b1, b2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hki : k = i <;> by_cases hkj : k = j
    · have hij : i = j := hki.symm.trans hkj; subst hij; rfl
    · simp [hkj]
    · simp [hki]
    · simp [hki]
  have h21 : T b2 b1 i j r s = T b2 b1 j i r s := by
    dsimp only [T, b1, b2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hki : k = i <;> by_cases hkj : k = j
    · have hij : i = j := hki.symm.trans hkj; subst hij; rfl
    · simp [hkj]
    · simp [hki]
    · simp [hki]
  have h22 : T b2 b2 i j r s = T b2 b2 j i r s := by
    dsimp only [T, b2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj]
  have h13 : T b1 b3 i j r s = T b3 b1 j i r s := by
    dsimp only [T, b1, b3]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : k = i ∧ i = r ∧ k = s
    · rcases h with ⟨rfl, rfl, hrs⟩; subst hrs; ring
    · have lhs0 : (if k = i ∧ i = r then S k else 0) *
          (if k = s then m j * anTrigBeta y j k else 0) = 0 := by
        by_cases h1 : k = i ∧ i = r
        · by_cases h2 : k = s
          · exact absurd ⟨h1.1, h1.2, h2⟩ h
          · simp only [h2, ↓reduceIte, mul_zero]
        · simp only [h1, ↓reduceIte, zero_mul]
      have rhs0 : (if k = r then m j * anTrigBeta y j k else 0) *
          (if k = i ∧ i = s then S k else 0) = 0 := by
        by_cases h1 : k = r
        · by_cases h2 : k = i ∧ i = s
          · exact absurd ⟨h2.1, h2.1.symm.trans h1, h2.1.trans h2.2⟩ h
          · simp only [h2, ↓reduceIte, mul_zero]
        · simp only [h1, ↓reduceIte, zero_mul]
      simp only [mul_assoc, lhs0, rhs0, mul_zero]
  have h31 : T b3 b1 i j r s = T b1 b3 j i r s := by
    dsimp only [T, b1, b3]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : k = j ∧ j = s ∧ k = r
    · rcases h with ⟨rfl, rfl, hsr⟩; subst hsr; ring
    · have lhs0 : (if k = r then m i * anTrigBeta y i k else 0) *
          (if k = j ∧ j = s then S k else 0) = 0 := by
        by_cases h1 : k = r
        · by_cases h2 : k = j ∧ j = s
          · exact absurd ⟨h2.1, h2.2, h1⟩ h
          · simp only [h2, ↓reduceIte, mul_zero]
        · simp only [h1, ↓reduceIte, zero_mul]
      have rhs0 : (if k = j ∧ j = r then S k else 0) *
          (if k = s then m i * anTrigBeta y i k else 0) = 0 := by
        by_cases h1 : k = j ∧ j = r
        · by_cases h2 : k = s
          · exact absurd ⟨h1.1, h1.1.symm.trans h2, h1.1.trans h1.2⟩ h
          · simp only [h2, ↓reduceIte, mul_zero]
        · simp only [h1, ↓reduceIte, zero_mul]
      simp only [mul_assoc, lhs0, rhs0, mul_zero]
  have h33 : T b3 b3 i j r s = T b3 b3 j i r s := by
    dsimp only [T, b3]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hkr : k = r
    · subst hkr; by_cases hks : k = s
      · subst hks; ring
      · simp [hks]
    · simp [hkr]
  have hA1 : ∀ u v : Fin n,
      T b1 b4 u v r s + T b4 b1 u v r s + T b4 b4 u v r s = tildeA1 m y u v r s := fun u v ↦ by
    have h14 : T b1 b4 u v r s =
        if u = r ∧ v = s then m u * m v * ∑ q : Fin n, m q * anTrigBeta y u q * anTrigBeta y u v
        else 0 := by
      simp only [T, b1, b4]
      by_cases hur : u = r <;> by_cases hvs : v = s
      · simp only [hur, hvs, and_true, ↓reduceIte]
        rw [Finset.sum_eq_single r (fun k _ hkr ↦ by simp [hkr])
          (fun hr ↦ absurd (Finset.mem_univ r) hr)]
        simp only [↓reduceIte, S]
        rw [show (m r * ∑ q : Fin n, m q * anTrigBeta y r q) * (m s * anTrigBeta y r s) =
            m r * m s * ((∑ q : Fin n, m q * anTrigBeta y r q) * anTrigBeta y r s) by ring,
          Finset.sum_mul, Finset.mul_sum]
      · simp [hur, hvs]
      · simp [hur, hvs]
      · simp [hur, hvs]
    have h41 : T b4 b1 u v r s =
        if u = r ∧ v = s then m u * m v * ∑ q : Fin n, m q * anTrigBeta y u v * anTrigBeta y q v
        else 0 := by
      simp only [T, b1, b4]
      by_cases hur : u = r <;> by_cases hvs : v = s
      · simp only [hur, hvs, and_true, ↓reduceIte]
        rw [Finset.sum_eq_single s (fun k _ hks ↦ by simp [hks])
          (fun hs ↦ absurd (Finset.mem_univ s) hs)]
        simp only [↓reduceIte, S]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [anTrigBeta_swap y s r, anTrigBeta_swap y s q]; ring
      · simp [hur, hvs]
      · simp [hur, hvs]
      · simp [hur, hvs]
    have h44 : T b4 b4 u v r s =
        if u = r ∧ v = s then m u * m v * ∑ q : Fin n, m q * anTrigBeta y u q * anTrigBeta y v q
        else 0 := by
      simp only [T, b4]
      by_cases hur : u = r <;> by_cases hvs : v = s
      · simp only [hur, hvs, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [anTrigBeta_swap y q r, anTrigBeta_swap y q s]; ring
      · simp [hur, hvs]
      · simp [hur, hvs]
      · simp [hur, hvs]
    rw [h14, h41, h44, tildeA1]
    by_cases h : u = r ∧ v = s
    · simp only [h.1, h.2, and_self, ↓reduceIte, ← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun q _ ↦ by ring
    · simp [h]
  have hA2 : ∀ u v : Fin n,
      T b3 b2 u v r s - T b4 b2 v u r s - T b4 b3 v u r s = tildeA2 m y u v r s := fun u v ↦ by
    have ht32 : T b3 b2 u v r s =
        if v = r then m u * m v * m s * (anTrigBeta y u v * anTrigBeta y s v) else 0 := by
      simp only [T, b3, b2]
      by_cases hvr : v = r
      · subst hvr
        rw [Finset.sum_eq_single v (fun k _ hkv ↦ by simp [hkv])
          (fun hv ↦ absurd (Finset.mem_univ v) hv)]
        simp only [↓reduceIte]; ring
      · simp only [hvr, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hkr : k = r
        · subst hkr; simp [Ne.symm hvr]
        · simp [hkr]
    have ht42 : T b4 b2 v u r s =
        if v = r then m u * m v * m s * (anTrigBeta y u v * anTrigBeta y s u) else 0 := by
      simp only [T, b4, b2]
      by_cases hvr : v = r
      · subst hvr
        rw [Finset.sum_eq_single u (fun k _ hku ↦ by simp [hku])
          (fun hu ↦ absurd (Finset.mem_univ u) hu)]
        simp only [↓reduceIte]; ring
      · simp [hvr]
    have ht43 : T b4 b3 v u r s =
        if v = r then m u * m v * m s * (anTrigBeta y s v * anTrigBeta y u s) else 0 := by
      simp only [T, b4, b3]
      by_cases hvr : v = r
      · subst hvr
        rw [Finset.sum_eq_single s (fun k _ hks ↦ by simp [hks])
          (fun hs ↦ absurd (Finset.mem_univ s) hs)]
        simp only [↓reduceIte]; ring
      · simp [hvr]
    rw [ht32, ht42, ht43, tildeA2]
    by_cases hvr : v = r
    · subst hvr; simp only [↓reduceIte]
      rw [anTrigBeta_swap y s u, anTrigBeta_swap y s v]; ring
    · simp [hvr]
  have hA3 : ∀ u v : Fin n,
      T b2 b3 u v r s - T b2 b4 v u r s - T b3 b4 v u r s = tildeA2 m y v u s r := fun u v ↦ by
    have ht23 : T b2 b3 u v r s =
        if u = s then m v * m u * m r * (anTrigBeta y v u * anTrigBeta y r u) else 0 := by
      simp only [T, b2, b3]
      by_cases hus : u = s
      · subst hus
        rw [Finset.sum_eq_single u (fun k _ hku ↦ by simp [hku])
          (fun hu ↦ absurd (Finset.mem_univ u) hu)]
        simp only [↓reduceIte]; ring
      · simp only [hus, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hku : k = u
        · subst hku; simp [hus]
        · simp [hku]
    have ht24 : T b2 b4 v u r s =
        if u = s then m v * m u * m r * (anTrigBeta y r v * anTrigBeta y v u) else 0 := by
      simp only [T, b2, b4]
      by_cases hus : u = s
      · subst hus
        rw [Finset.sum_eq_single v (fun k _ hkv ↦ by simp [hkv])
          (fun hv ↦ absurd (Finset.mem_univ v) hv)]
        simp only [↓reduceIte]; ring
      · simp [hus]
    have ht34 : T b3 b4 v u r s =
        if u = s then m v * m u * m r * (anTrigBeta y v r * anTrigBeta y r u) else 0 := by
      simp only [T, b3, b4]
      by_cases hus : u = s
      · subst hus
        rw [Finset.sum_eq_single r (fun k _ hkr ↦ by simp [hkr])
          (fun hr ↦ absurd (Finset.mem_univ r) hr)]
        simp only [↓reduceIte]; ring
      · simp [hus]
    rw [ht23, ht24, ht34, tildeA2]
    by_cases hus : u = s
    · subst hus; simp only [↓reduceIte]
      rw [anTrigBeta_swap y r v, anTrigBeta_swap y r u, anTrigBeta_swap y v r]; ring
    · simp [hus]
  rw [hquad i j r s, hquad j i r s, h11, h12, h21, h22, h13, h31, h33, hA1 i j, hA1 j i]
  linear_combination hA2 i j - hA2 j i + hA3 i j - hA3 j i

private lemma tildeA1_antisymm_eq {m y : Fin n → ℂ} (hy : y ∈ anTrigDomain n) (i j r s : Fin n) :
    tildeA1 m y i j r s - tildeA1 m y j i r s =
      ((if i = r ∧ j = s then 1 else 0) - (if j = r ∧ i = s then 1 else 0)) * m i * m j *
        (anTrigParamSum m - m i - m j + (m i + m j) * anTrigBeta y i j ^ 2) := by
  by_cases hij : i = j
  · subst hij; simp [tildeA1]
  · have hq : ∀ u v : Fin n, u ≠ v →
        (∑ q : Fin n, m q *
          (anTrigBeta y u v * anTrigBeta y u q +
            anTrigBeta y u v * anTrigBeta y q v +
            anTrigBeta y u q * anTrigBeta y v q)) =
          anTrigParamSum m - m u - m v + (m u + m v) * anTrigBeta y u v ^ 2 := fun u v huv ↦ by
      have hpt : ∀ q : Fin n,
          m q * (anTrigBeta y u v * anTrigBeta y u q +
            anTrigBeta y u v * anTrigBeta y q v +
            anTrigBeta y u q * anTrigBeta y v q) =
          m q + (if q = u then m u * (anTrigBeta y u v ^ 2 - 1) else 0) +
            (if q = v then m v * (anTrigBeta y u v ^ 2 - 1) else 0) := fun q ↦ by
        by_cases hqu : q = u
        · subst hqu; simp only [↓reduceIte, huv, anTrigBeta_self]; ring
        · by_cases hqv : q = v
          · subst hqv; simp only [huv.symm, ↓reduceIte, anTrigBeta_self]; ring
          · simp only [hqu, hqv, ↓reduceIte]
            rw [anTrigBeta_three_cyclic hy huv (Ne.symm hqu) (Ne.symm hqv)]; ring
      have hsum : (∑ q : Fin n, m q *
          (anTrigBeta y u v * anTrigBeta y u q +
            anTrigBeta y u v * anTrigBeta y q v +
            anTrigBeta y u q * anTrigBeta y v q)) =
          (∑ q : Fin n, m q) +
            (∑ q : Fin n, if q = u then m u * (anTrigBeta y u v ^ 2 - 1) else 0) +
            (∑ q : Fin n, if q = v then m v * (anTrigBeta y u v ^ 2 - 1) else 0) := by
        simp_rw [hpt, Finset.sum_add_distrib]
      have hu : (∑ q : Fin n, if q = u then m u * (anTrigBeta y u v ^ 2 - 1) else 0) =
          m u * (anTrigBeta y u v ^ 2 - 1) := by simp
      have hv : (∑ q : Fin n, if q = v then m v * (anTrigBeta y u v ^ 2 - 1) else 0) =
          m v * (anTrigBeta y u v ^ 2 - 1) := by simp
      rw [hsum, hu, hv, ← anTrigParamSum_def]; ring
    simp only [tildeA1]
    rw [hq i j hij, hq j i (Ne.symm hij), anTrigBeta_swap y j i]
    split_ifs <;> ring

private lemma tildeA2_eq_reduced {m y : Fin n → ℂ} (hy : y ∈ anTrigDomain n) (i j r s : Fin n) :
    tildeA2 m y i j r s =
      (if i = j ∧ j = r then m i ^ 2 * m s * anTrigBeta y i s ^ 2 else 0) +
        (if j = r ∧ i = s then m i ^ 2 * m j * anTrigBeta y i j ^ 2 else 0) +
        (if j = r ∧ j = s then m i * m j ^ 2 * anTrigBeta y i j ^ 2 else 0) +
        (if j = r ∧ i ≠ j ∧ i ≠ s ∧ j ≠ s then m i * m j * m s else 0) := by
  simp only [tildeA2]
  by_cases hjr : j = r
  · subst hjr
    by_cases hij : i = j
    · subst hij
      by_cases hjs : i = s
      · subst hjs; simp
      · simp [hjs]; ring
    · by_cases his : i = s
      · subst his
        have hjs : j ≠ i := Ne.symm hij
        simp [hij, hjs]; ring
      · by_cases hjs : j = s
        · subst hjs; simp [hij]; ring
        · simp only [hij, his, hjs, ↓reduceIte, ne_eq, not_false_eq_true, and_self,
            false_and, and_false, zero_add, add_zero]
          have hcyc := anTrigBeta_three_cyclic hy hij his hjs
          linear_combination (m i * m j * m s) * hcyc
  · simp [hjr]

private lemma quadA_antisymm_eq (m : Fin n → ℂ) {y : Fin n → ℂ} (hy : y ∈ anTrigDomain n)
    (i j r s : Fin n) :
    quadA m y i j r s - quadA m y j i r s =
      anTrigParamSum m * m r * m s *
        ((if i = r ∧ j = s then 1 else 0) - (if j = r ∧ i = s then 1 else 0)) +
      m r * m s *
        (m i * ((if j = r then 1 else 0) - (if j = s then 1 else 0)) +
          m j * ((if i = s then 1 else 0) - (if i = r then 1 else 0))) := by
  rw [quadA_antisymm_eq_tilde, tildeA1_antisymm_eq hy,
    tildeA2_eq_reduced hy i j r s, tildeA2_eq_reduced hy j i r s,
    tildeA2_eq_reduced hy i j s r, tildeA2_eq_reduced hy j i s r]
  have hsq : anTrigBeta y s r ^ 2 = anTrigBeta y r s ^ 2 := by
    rw [anTrigBeta_swap y s r]; ring
  by_cases hir : i = r <;> by_cases his : i = s <;>
    by_cases hjr : j = r <;> by_cases hjs : j = s <;>
    by_cases hrs : r = s <;> by_cases hij : i = j <;>
    simp_all [anTrigBeta_self] <;> ring

private lemma linB_antisymm_eq_zero (b c : ℂ) (m y : Fin n → ℂ) (i j r s : Fin n) :
    linB b c m y i j r s - linB b c m y j i r s = 0 := by
  let L : Fin n → Fin n → Fin n → Fin n → ℂ :=
    fun u p v q ↦ ∑ k : Fin n, m k * vBeta m y k u p * vConst b c m k v q
  have hB : ∀ u v p q : Fin n, linB b c m y u v p q = L u p v q + L v q u p := fun u v p q ↦ by
    simp only [linB, L, mul_add, Finset.sum_add_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hL : ∀ u p v q : Fin n, L u p v q =
      (if v = q then c * m v * vBeta m y v u p else 0) +
        b * m v * m q * (vBeta m y v u p + vBeta m y q u p) := fun u p v q ↦ by
    have hpt : ∀ k : Fin n, m k * vBeta m y k u p * vConst b c m k v q =
        (if k = v ∧ v = q then c * m v * vBeta m y v u p else 0) +
        (if k = v then b * m v * m q * vBeta m y v u p else 0) +
        (if k = q then b * m v * m q * vBeta m y q u p else 0) +
        (if v = q then b * m v else 0) * (m k * vBeta m y k u p) := fun k ↦ by
      simp only [vConst]
      by_cases hkv : k = v
      · subst hkv
        by_cases hvq : k = q
        · subst hvq; simp; ring
        · simp [hvq]; ring
      · by_cases hkq : k = q
        · subst hkq; simp [hkv, Ne.symm hkv]; ring
        · by_cases hvq : v = q
          · subst hvq; simp [hkv]; ring
          · simp [hkv, hkq, hvq]
    simp only [L, hpt, Finset.sum_add_distrib, ← Finset.mul_sum, sum_mul_vBeta_eq_zero, mul_zero,
      add_zero]
    have h1 : (∑ k : Fin n, if k = v ∧ v = q then c * m v * vBeta m y v u p else 0) =
        if v = q then c * m v * vBeta m y v u p else 0 := by
      by_cases hvq : v = q <;> simp [hvq]
    simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  rw [hB i j r s, hB j i r s, hL i r j s, hL j s i r, hL j r i s, hL i s j r]
  clear hB hL
  simp only [vBeta]
  by_cases hij : i = j
  · subst hij; ring
  · have hji := Ne.symm hij
    by_cases hrs : r = s
    · subst hrs
      by_cases hir : i = r
      · subst hir; simp [hij, hji]; ring
      · have hri := Ne.symm hir
        by_cases hjr : j = r
        · subst hjr; simp [hij, hji]; ring
        · have hrj := Ne.symm hjr
          simp [hij, hji, hir, hri, hjr, hrj]; ring
    · have hsr := Ne.symm hrs
      by_cases hir : i = r
      · subst hir
        by_cases hjs : j = s
        · subst hjs
          rw [anTrigBeta_swap y j i]; simp [hrs, hsr]; ring
        · have hsj := Ne.symm hjs
          simp [hrs, hsr, hij, hji, hjs, hsj]; ring
      · have hri := Ne.symm hir
        by_cases his : i = s
        · subst his
          by_cases hjr : j = r
          · subst hjr
            rw [anTrigBeta_swap y j i]; simp [hrs, hsr]; ring
          · have hrj := Ne.symm hjr
            simp [hrs, hsr, hij, hji, hjr, hrj]; ring
        · have hsi := Ne.symm his
          by_cases hjr : j = r
          · subst hjr; simp [hrs, hsr, hij, hji, his, hsi]; ring
          · have hrj := Ne.symm hjr
            by_cases hjs : j = s
            · subst hjs; simp [hrs, hsr, hij, hji, hir, hri]; ring
            · have hsj := Ne.symm hjs
              simp [hrs, hsr, hij, hji, hir, hri, his, hsi, hjr, hrj, hjs, hsj]

private lemma constC_antisymm_eq (b c : ℂ) (m : Fin n → ℂ) (i j r s : Fin n) :
    constC b c m i j r s - constC b c m j i r s =
      b * m r * m s * (b * anTrigParamSum m + 2 * c) *
        ((if i = r ∧ j = s then 1 else 0) - (if j = r ∧ i = s then 1 else 0)) +
      b ^ 2 * m r * m s *
        (m j * ((if i = r then 1 else 0) - (if i = s then 1 else 0)) +
          m i * ((if j = s then 1 else 0) - (if j = r then 1 else 0))) := by
  have hC : ∀ u v : Fin n, constC b c m u v r s =
      (if v = s then c * m v * vConst b c m v u r else 0) +
      b * m v * m s * (vConst b c m v u r + vConst b c m s u r) +
      (if v = s then b * m v *
        (2 * b * m u * m r + if u = r then (b * anTrigParamSum m + c) * m u else 0) else 0) :=
    fun u v ↦ by
      have hpt : ∀ k : Fin n, m k * vConst b c m k u r * vConst b c m k v s =
          (if k = v ∧ v = s then c * m v * vConst b c m v u r else 0) +
          (if k = v then b * m v * m s * vConst b c m v u r else 0) +
          (if k = s then b * m v * m s * vConst b c m s u r else 0) +
          (if v = s then b * m v else 0) * (m k * vConst b c m k u r) := fun k ↦ by
        conv_lhs => rhs; dsimp only [vConst]
        by_cases hkv : k = v
        · subst hkv
          by_cases hks : k = s
          · subst hks; simp; ring
          · simp [hks]; ring
        · by_cases hks : k = s
          · subst hks; simp [hkv, Ne.symm hkv]; ring
          · by_cases hvs : v = s
            · subst hvs; simp [hkv]; ring
            · simp [hkv, hks, hvs]
      simp only [constC, hpt, Finset.sum_add_distrib, ← Finset.mul_sum, sum_mul_vConst_eq]
      have h1 : (∑ k : Fin n, if k = v ∧ v = s then c * m v * vConst b c m v u r else 0) =
          if v = s then c * m v * vConst b c m v u r else 0 := by
        by_cases hvs : v = s <;> simp [hvs]
      simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases hvs : v = s <;> simp [hvs] <;> ring
  rw [hC i j, hC j i]
  clear hC
  simp only [vConst]
  by_cases hij : i = j
  · subst hij; ring
  · have hji := Ne.symm hij
    by_cases hrs : r = s
    · subst hrs
      by_cases hir : i = r
      · subst hir; simp [hij, hji]; ring
      · have hri := Ne.symm hir
        by_cases hjr : j = r
        · subst hjr; simp [hij, hji]; ring
        · have hrj := Ne.symm hjr
          simp [hij, hji, hir, hri, hjr, hrj]; ring
    · have hsr := Ne.symm hrs
      by_cases hir : i = r
      · subst hir
        by_cases hjs : j = s
        · subst hjs; simp [hrs, hsr]; ring
        · have hsj := Ne.symm hjs
          simp [hrs, hsr, hij, hji, hjs, hsj]; ring
      · have hri := Ne.symm hir
        by_cases his : i = s
        · subst his
          by_cases hjr : j = r
          · subst hjr; simp [hrs, hsr]; ring
          · have hrj := Ne.symm hjr
            simp [hsr, hij, hji, hjr]; ring
        · have hsi := Ne.symm his
          by_cases hjr : j = r
          · subst hjr; simp [hrs, hsr, hij, hji, his, hsi]; ring
          · have hrj := Ne.symm hjr
            by_cases hjs : j = s
            · subst hjs; simp [hsr, hij, hji, hir]; ring
            · have hsj := Ne.symm hjs
              simp [hsr, hij, hji, hir, his, hsi, hjr, hjs, hsj]

/-- Unscaled antisymmetric $V Q^{-1} V$ identity, valid without assuming $b M + c \neq 0$. -/
theorem anTrig_V_invQ_V_antisymm (b c : ℂ) {m y : Fin n → ℂ} (hm : ∀ k, m k ≠ 0)
    (hy : y ∈ anTrigDomain n) (i j r s : Fin n) :
    ∑ k : Fin n, (1 / m k) *
        (anTrigV b c m y i r k * anTrigV b c m y j k s -
          anTrigV b c m y j r k * anTrigV b c m y i k s) =
      m r * m s *
        ((anTrigParamSum m * (b ^ 2 + 1) + 2 * b * c) *
            ((if i = r ∧ j = s then 1 else 0) - (if j = r ∧ i = s then 1 else 0)) +
          (1 - b ^ 2) * m i * ((if j = r then 1 else 0) - (if j = s then 1 else 0)) +
          (1 - b ^ 2) * m j * ((if i = s then 1 else 0) - (if i = r then 1 else 0))) := by
  have hsub : ∑ k : Fin n, (1 / m k) *
      (anTrigV b c m y i r k * anTrigV b c m y j k s -
        anTrigV b c m y j r k * anTrigV b c m y i k s) =
      (∑ k : Fin n, (1 / m k) * anTrigV b c m y i r k * anTrigV b c m y j k s) -
      ∑ k : Fin n, (1 / m k) * anTrigV b c m y j r k * anTrigV b c m y i k s := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsub, vInvQ_split b c hm i j r s, vInvQ_split b c hm j i r s]
  have hA := quadA_antisymm_eq m hy i j r s
  have hB := linB_antisymm_eq_zero b c m y i j r s
  have hC := constC_antisymm_eq b c m i j r s
  linear_combination hA + hB + hC

/-- **Lemma 4.6**: explicit constant formula for
$\lambda_{[ij]rs} = \lambda_{ijrs} - \lambda_{jirs}$. -/
theorem anTrigLambda_antisymm (b c : ℂ) {m y : Fin n → ℂ} (hm : ∀ k, m k ≠ 0)
    (hy : y ∈ anTrigDomain n) (h1 : b * anTrigParamSum m + c ≠ 0) (i j r s : Fin n) :
    anTrigLambda b c m y i j r s - anTrigLambda b c m y j i r s =
      (m r * m s / (b * anTrigParamSum m + c)) *
        ((anTrigParamSum m * (b ^ 2 + 1) + 2 * b * c) *
            ((if i = r ∧ j = s then 1 else 0) - (if j = r ∧ i = s then 1 else 0)) +
          (1 - b ^ 2) * m i * ((if j = r then 1 else 0) - (if j = s then 1 else 0)) +
          (1 - b ^ 2) * m j * ((if i = s then 1 else 0) - (if i = r then 1 else 0))) := by
  have hcomb : anTrigLambda b c m y i j r s - anTrigLambda b c m y j i r s =
      (1 / (b * anTrigParamSum m + c)) *
        ∑ k : Fin n, (1 / m k) *
          (anTrigV b c m y i r k * anTrigV b c m y j k s -
            anTrigV b c m y j r k * anTrigV b c m y i k s) := by
    simp only [anTrigLambda_def, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hcomb, anTrig_V_invQ_V_antisymm b c hm hy]
  field_simp [h1]

end AnTrigVV

end Papers.arxiv_2407_20349
