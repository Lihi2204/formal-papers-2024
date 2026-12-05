module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aritra Bhattacharya, "The monomial
   expansion formula for Hall-Littlewood $P$-polynomials", arXiv:2407.14652,
   https://arxiv.org/abs/2407.14652. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_14652.AhaLift

/-!
# Section 6 Recursions and Initial Conditions for $\Psi_T$

This module formalizes Section 6 and the Introduction Theorem of `arXiv:2407.14652`:
parabolic stabilizer factorizations and highest-weight initial conditions for $\Psi_T$,
one-column recursions, the fundamental commutation lemma for $t T_j^{-1}$ and $T_j$ acting on
$\sum_{C \in B(\varpi_\ell)} X^{\vec{C}} \Psi_{C \otimes K}$, two-column recursions, and the
general $r$-column Hecke algebra lift of Klostermann's recursions.

## Main declarations

* `Papers.arxiv_2407_14652.stabSubgroup_add_fundWeight_eq_inf`,
  `oneLambdaFin_mu_eq_sum_uCol_mul`, `parabolicColCoord_oneLambdaFin_of_ssyt`,
  `parabolicColCoord_oneLambdaFin_of_not_ssyt`, `PsiFin_hwTableau`, `Psi_hwTableau`,
  `PsiFin_cons_hwTableau`, `Psi_cons_hwTableau`, `PsiFin_twoCol_hwCol`, `intro_theorem_Psi`:
  parabolic factorization of $\mathbf{1}_\mu$, initial conditions for $\Psi_{F \otimes T^0_\mu}$
  and $\Psi_{T^0_\lambda}$, and the Introduction Theorem combining vanishing on non-semistandard
  fillings with the highest-weight evaluation.
* `Papers.arxiv_2407_14652.PsiFin_oneCol_hwTableau_rec`, `Psi_oneCol_hwTableau_rec`,
  `PsiFin_oneCol_rec`, `Psi_oneCol_rec`: one-column recursions for $\Psi_{E \otimes T^0_\lambda}$
  and $\Psi_E$.
* `Papers.arxiv_2407_14652.fCoeff`, `gCoeff`, `T_mul_sum_Xpow_Psi`,
  `t_invT_mul_sum_Xpow_Psi`, `laurentCoord_t_invT_mul_Psi_mul_Xpow`,
  `laurentCoord_T_mul_Psi_mul_Xpow`: coefficient formulas and the fundamental lemma for left
  multiplication of column-indexed Laurent sums by $t T_j^{-1}$ and $T_j$.
* `Papers.arxiv_2407_14652.PsiFin_twoCol_hwTableau_rec`, `PsiFin_twoCol_rec`,
  `PsiFin_twoCol_rec_of_le`, `PsiFin_twoCol_rec_of_ge`: two-column recursions for
  $\Psi_{F \otimes E \otimes T^0_\mu}$ and $\Psi_{F \otimes E}$.
* `Papers.arxiv_2407_14652.colFromRight`, `signChangeIndices`, `PsiFin_rec_rcols`,
  `PsiFin_rec_rcols_of_isSemistandard`, `PsiFin_rec_rcols_nil`, `Psi_rec_rcols`,
  `theorem_Psirecrcols`: right-to-left column indexing, sign-change index sets, and the general
  $r$-column recursion for $\Psi_{T \otimes T^0_\mu}$.

## Source correspondence

Compiled source: `Klostermann_arxiv.tex` (`arXiv:2407.14652`):

* Introduction Theorem (§1): `intro_theorem_Psi`.
* `\label{Psiinitialcondition}` (§6.1): `stabSubgroup_add_fundWeight_eq_inf`,
  `oneLambdaFin_mu_eq_sum_uCol_mul`, `PsiFin_cons_hwTableau`, `PsiFin_hwTableau`,
  `Psi_cons_hwTableau`, `Psi_hwTableau`, `PsiFin_twoCol_hwCol`.
* `\label{Psirecess1col}` (§6.3): `PsiFin_oneCol_hwTableau_rec`, `Psi_oneCol_hwTableau_rec`,
  `PsiFin_oneCol_rec`, `Psi_oneCol_rec`.
* `\label{TXPsi}` (§6.4): `fCoeff`, `gCoeff`, `t_invT_mul_sum_Xpow_Psi`,
  `T_mul_sum_Xpow_Psi`.
* `\label{Psirecess2col}`, `\label{eq:psirecmod2cols}` (§6.5):
  `PsiFin_twoCol_hwTableau_rec`, `PsiFin_twoCol_rec`, `PsiFin_twoCol_rec_of_le`,
  `PsiFin_twoCol_rec_of_ge`.
* `\label{Psirecrcols}`, `\label{eq:mainrec}` (§6.2, §6.6): `colFromRight`,
  `signChangeIndices`, `PsiFin_rec_rcols`, `PsiFin_rec_rcols_of_isSemistandard`,
  `PsiFin_rec_rcols_nil`, `Psi_rec_rcols`, `theorem_Psirecrcols`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_14652

open TauCeti TauCeti.BraidGroup

/-! ### Initial conditions -/

section InitialConditions

/-- For any two antitone weights $\mu, \nu \in \mathbb{Z}^n$, the stabilizer of $\mu + \nu$
equals the intersection of their stabilizers. -/
theorem stabSubgroup_add_eq_inf {n : ℕ} {μ ν : Fin n → ℤ} (hμ : Antitone μ) (hν : Antitone ν) :
    stabSubgroup (μ + ν) = stabSubgroup μ ⊓ stabSubgroup ν := by
  have hsum : Antitone (μ + ν) := hμ.add hν
  apply le_antisymm
  · rw [stabSubgroup_eq_parabolic hsum, stabSubgroup_eq_parabolic hμ,
      stabSubgroup_eq_parabolic hν, le_inf_iff]
    constructor <;> apply CoxeterSystem.parabolic_mono <;> intro i hi <;>
      simp only [Set.mem_ofPred_eq, Pi.add_apply] at hi ⊢
    · have hle : strand i ≤ strandSucc i :=
        Fin.le_def.mpr (by rw [val_strand, val_strandSucc]; omega)
      have h1 : μ (strandSucc i) ≤ μ (strand i) := hμ hle
      have h2 : ν (strandSucc i) ≤ ν (strand i) := hν hle
      omega
    · have hle : strand i ≤ strandSucc i :=
        Fin.le_def.mpr (by rw [val_strand, val_strandSucc]; omega)
      have h1 : μ (strandSucc i) ≤ μ (strand i) := hμ hle
      have h2 : ν (strandSucc i) ≤ ν (strand i) := hν hle
      omega
  · intro w hw
    rw [Subgroup.mem_inf, mem_stabSubgroup_iff, mem_stabSubgroup_iff] at hw
    rw [mem_stabSubgroup_iff, HeckeAlgebra.permActWeight_add, hw.1, hw.2]

/-- For an antitone weight $\mu \in \mathbb{N}^n$ and any $\ell$, the stabilizer of
$\varpi_\ell + \mu$ equals $S_{n, \mu} \cap S_{n, \varpi_\ell}$. -/
theorem stabSubgroup_add_fundWeight_eq_inf {n ℓ : ℕ} {mu : Fin n → ℕ} (hmu : Antitone mu) :
    stabSubgroup (fundWeight n ℓ + weightToInt mu) =
      stabSubgroup (weightToInt mu) ⊓ stabSubgroup (fundWeight n ℓ) := by
  have hmu' : Antitone (weightToInt mu) :=
    (isDominant_iff _).mp ((isDominant_weightToInt_iff mu).mpr ((isDominantNat_iff mu).mpr hmu))
  rw [stabSubgroup_add_eq_inf (antitone_fundWeight n ℓ) hmu', inf_comm]

/-- The stabilizer symmetrizer of the zero weight in `Hfin n` equals `oneZeroFin n`. -/
@[simp]
theorem oneLambdaFin_zero (n : ℕ) : oneLambdaFin (0 : Fin n → ℤ) = oneZeroFin n := by
  have h0 : Antitone (0 : Fin n → ℤ) := fun _ _ _ ↦ le_rfl
  rw [oneLambdaFin_eq_parabolicSymm h0, oneZeroFin_def,
    HeckeAlgebra.FiniteGL.oneZero_eq_parabolicSymm_univ]
  congr 1
  ext i
  simp [HeckeAlgebra.mem_stabilizerGenSet_iff]

/-- The stabilizer symmetrizer of the zero weight in `H n` equals `oneZeroH n`. -/
@[simp]
theorem oneLambda_zero (n : ℕ) : oneLambda (0 : Fin n → ℤ) = oneZeroH n := by
  rw [oneLambda_def, oneLambdaFin_zero, ofFinite_oneZeroFin]

/-- If a column $F$ contains every index $< m$, then its Grassmannian permutation $u_F$ fixes
every index $< m$ pointwise. -/
theorem uCol_apply_eq_self_of_forall_lt_mem {n m : ℕ} {F : Finset (Fin n)}
    (hmem : ∀ i : Fin n, i.1 < m → i ∈ F) {a : Fin n} (ha : a.1 < m) :
    uCol F a = a := by
  have haF : a.1 < F.card := by
    have hsub : hwCol n (a.1 + 1) ⊆ F := by
      intro x hx
      rw [mem_hwCol] at hx
      exact hmem x (by omega)
    have hle := Finset.card_le_card hsub
    rw [card_hwCol (by omega)] at hle
    omega
  rw [uCol_apply_lt F haF]
  apply Fin.ext
  have hge : a.1 ≤ (Equiv.Perm.sortedGet F ⟨a.1, haF⟩).1 := le_val_sortedGet F ⟨a.1, haF⟩
  have hrank : Equiv.Perm.rankCount F (a.1 + 1) = a.1 + 1 := by
    rw [Equiv.Perm.rankCount_def]
    have hfilt : (F.filter fun x : Fin n ↦ x.1 < a.1 + 1) = hwCol n (a.1 + 1) := by
      ext x
      simp only [Finset.mem_filter, mem_hwCol, and_iff_right_iff_imp]
      intro hx
      exact hmem x (by omega)
    rw [hfilt, card_hwCol (by omega)]
  have hlt : (Equiv.Perm.sortedGet F ⟨a.1, haF⟩).1 < a.1 + 1 := by
    rw [Equiv.Perm.sortedGet_val_lt_iff_le_rankCount, hrank]
  omega

/-- If $F$ forms a semistandard column pair to the left of the highest-weight column of length
$\ell(\mu)$, then $u_F \in S_{n, \mu}$. -/
theorem uCol_mem_stabSubgroup_of_colPairSSYT {n : ℕ} {mu : Fin n → ℕ} (hmu : Antitone mu)
    {F : Finset (Fin n)} (hF : ColPairSSYT F (hwCol n (weightLen mu))) :
    uCol F ∈ stabSubgroup (weightToInt mu) := by
  have hmem : ∀ i : Fin n, i.1 < weightLen mu → i ∈ F :=
    ((colPairSSYT_hwCol_iff (weightLen_le mu)).mp hF).2
  have hfix : ∀ a : Fin n, a.1 < weightLen mu → uCol F a = a :=
    fun a ha ↦ uCol_apply_eq_self_of_forall_lt_mem hmem ha
  rw [mem_stabSubgroup_iff]
  funext x
  rw [HeckeAlgebra.permActWeight_apply, weightToInt_apply, weightToInt_apply]
  congr 1
  by_cases hx : x.1 < weightLen mu
  · have hinv : (uCol F)⁻¹ x = x := by
      apply (uCol F).injective
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, hfix x hx]
    rw [hinv]
  · have hmu_x : mu x = 0 := by
      by_contra hne
      exact hx ((lt_weightLen_iff hmu x).mpr (Nat.pos_of_ne_zero hne))
    have hinv_ge : ¬ ((uCol F)⁻¹ x).1 < weightLen mu := by
      intro hlt
      have heq := hfix ((uCol F)⁻¹ x) hlt
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at heq
      exact hx (heq ▸ hlt)
    have hmu_inv : mu ((uCol F)⁻¹ x) = 0 := by
      by_contra hne
      exact hinv_ge ((lt_weightLen_iff hmu ((uCol F)⁻¹ x)).mpr (Nat.pos_of_ne_zero hne))
    rw [hmu_inv, hmu_x]

/-- For an antitone weight $\mu \in \mathbb{N}^n$ and any $\ell$, the symmetrizer
$\mathbf{1}_{\varpi_\ell + \mu}$ lies in the maximal parabolic subalgebra `HfinParabolic n ℓ`. -/
theorem oneLambdaFin_add_fundWeight_mem_HfinParabolic {n ℓ : ℕ} {mu : Fin n → ℕ}
    (hmu : Antitone mu) :
    oneLambdaFin (fundWeight n ℓ + weightToInt mu) ∈ HfinParabolic n ℓ := by
  let _ := Fintype.ofFinite (stabSubgroup (fundWeight n ℓ + weightToInt mu))
  rw [oneLambdaFin_eq_sum]
  refine Subalgebra.sum_mem _ fun ⟨w, hw⟩ _ ↦ Tw_mem_HfinParabolic ?_
  rw [stabSubgroup_add_fundWeight_eq_inf hmu] at hw
  exact hw.2

private lemma colPairSSYT_of_uCol_mul_mem_stabSubgroup {n ℓ : ℕ} {mu : Fin n → ℕ}
    (hmu : Antitone mu) (hlen : weightLen mu ≤ ℓ) {F : Finset (Fin n)} (hF : F.card = ℓ)
    {v : Equiv.Perm (Fin n)} (hv : v ∈ stabSubgroup (fundWeight n ℓ))
    (huv : uCol F * v ∈ stabSubgroup (weightToInt mu)) :
    ColPairSSYT F (hwCol n (weightLen mu)) := by
  rw [colPairSSYT_hwCol_iff (weightLen_le mu)]
  refine ⟨hF ▸ hlen, fun y hy ↦ ?_⟩
  have hyF : y ∈ (uCol F).prefixImage ℓ := by
    rw [Equiv.Perm.mem_prefixImage]
    by_contra hge
    push Not at hge
    set b : Fin n := (uCol F)⁻¹ y
    set a : Fin n := v⁻¹ b
    have hv_par : v ∈ (permCoxeterSystem n).parabolic (Equiv.Perm.grassmannianGenSet n ℓ) := by
      rwa [← stabSubgroup_fundWeight_eq_parabolic]
    have ha_iff : a.1 < ℓ ↔ (v a).1 < ℓ :=
      Equiv.Perm.mem_parabolic_grassmannianGenSet_iff.mp hv_par a
    have hva : v a = b := by
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    have ha_ge : ℓ ≤ a.1 := by
      by_contra ha_lt
      have hb_lt : b.1 < ℓ := ha_iff.mp (not_le.mp ha_lt) |> (hva ▸ ·)
      exact not_lt_of_ge hge hb_lt
    have hmu_a : mu a = 0 := by
      by_contra hne
      have ha_lt := (lt_weightLen_iff hmu a).mpr (Nat.pos_of_ne_zero hne)
      omega
    have hact := congrFun (mem_stabSubgroup_iff.mp huv) y
    rw [HeckeAlgebra.permActWeight_apply, weightToInt_apply, weightToInt_apply] at hact
    have hinv_y : (uCol F * v)⁻¹ y = a := by
      rw [mul_inv_rev, Equiv.Perm.mul_apply]
    rw [hinv_y, hmu_a] at hact
    have hy_pos : 0 < mu y := (lt_weightLen_iff hmu y).mp hy
    omega
  rwa [← hF, uCol_prefixImage] at hyF

private noncomputable def stabSubgroupFactorEquiv {n ℓ : ℕ} {mu : Fin n → ℕ}
    (hmu : Antitone mu) (hlen : weightLen mu ≤ ℓ) (hℓ : ℓ ≤ n) :
    {F : Finset (Fin n) // F.card = ℓ ∧ ColPairSSYT F (hwCol n (weightLen mu))} ×
        stabSubgroup (fundWeight n ℓ + weightToInt mu) ≃
      stabSubgroup (weightToInt mu) :=
  Equiv.ofBijective
    (fun ⟨⟨F, _, hss⟩, ⟨v, hv⟩⟩ ↦
      ⟨uCol F * v, by
        have hu : uCol F ∈ stabSubgroup (weightToInt mu) :=
          uCol_mem_stabSubgroup_of_colPairSSYT hmu hss
        rw [stabSubgroup_add_fundWeight_eq_inf hmu] at hv
        exact Subgroup.mul_mem _ hu hv.1⟩)
    ⟨by
      intro ⟨⟨F₁, hF₁, hss₁⟩, ⟨v₁, hv₁⟩⟩ ⟨⟨F₂, hF₂, hss₂⟩, ⟨v₂, hv₂⟩⟩ heq
      have hmul : uCol F₁ * v₁ = uCol F₂ * v₂ := congrArg Subtype.val heq
      have hu₁ : uCol F₁ ∈ minCosetReps (fundWeight n ℓ) := hF₁ ▸ uCol_mem_minCosetReps F₁
      have hu₂ : uCol F₂ ∈ minCosetReps (fundWeight n ℓ) := hF₂ ▸ uCol_mem_minCosetReps F₂
      have hv₁' : v₁ ∈ stabSubgroup (fundWeight n ℓ) :=
        ((stabSubgroup_add_fundWeight_eq_inf hmu) ▸ hv₁).2
      have hv₂' : v₂ ∈ stabSubgroup (fundWeight n ℓ) :=
        ((stabSubgroup_add_fundWeight_eq_inf hmu) ▸ hv₂).2
      have huniq := existsUnique_minCosetReps_mul (antitone_fundWeight n ℓ) (uCol F₁ * v₁)
      have hp₁ : (uCol F₁, v₁) = huniq.choose :=
        huniq.choose_spec.2 (uCol F₁, v₁) ⟨hu₁, hv₁', rfl⟩
      have hp₂ : (uCol F₂, v₂) = huniq.choose :=
        huniq.choose_spec.2 (uCol F₂, v₂) ⟨hu₂, hv₂', hmul⟩
      have hpair : (uCol F₁, v₁) = (uCol F₂, v₂) := hp₁.trans hp₂.symm
      have hF : F₁ = F₂ := uCol_injective (hF₁.trans hF₂.symm) (congrArg Prod.fst hpair)
      have hv : v₁ = v₂ := congrArg Prod.snd hpair
      exact Prod.ext (Subtype.ext hF) (Subtype.ext hv),
    by
      intro ⟨w, hw⟩
      obtain ⟨⟨u, v⟩, ⟨hu, hv, hwuv⟩, -⟩ :=
        existsUnique_minCosetReps_mul (antitone_fundWeight n ℓ) w
      have hu_mem : u ∈ minCosetReps (fundWeight n ℓ) := hu
      rw [sn_parabolic_quotients hℓ] at hu_mem
      obtain ⟨F, hF, rfl⟩ := hu_mem
      have hss : ColPairSSYT F (hwCol n (weightLen mu)) :=
        colPairSSYT_of_uCol_mul_mem_stabSubgroup hmu hlen hF hv (hwuv ▸ hw)
      have hu_stab : uCol F ∈ stabSubgroup (weightToInt mu) :=
        uCol_mem_stabSubgroup_of_colPairSSYT hmu hss
      have hv_mu : v ∈ stabSubgroup (weightToInt mu) := by
        have h : (uCol F)⁻¹ * (uCol F * v) ∈ stabSubgroup (weightToInt mu) :=
          Subgroup.mul_mem _ (Subgroup.inv_mem _ hu_stab) (hwuv ▸ hw)
        simpa only [inv_mul_cancel_left] using h
      have hv_sum : v ∈ stabSubgroup (fundWeight n ℓ + weightToInt mu) := by
        rw [stabSubgroup_add_fundWeight_eq_inf hmu]
        exact ⟨hv_mu, hv⟩
      exact ⟨(⟨F, hF, hss⟩, ⟨v, hv_sum⟩), Subtype.ext hwuv.symm⟩⟩

/-- Parabolic factorization of $\mathbf{1}_\mu$ in `Hfin n`: when $\mu$ is antitone and
$\ell(\mu) \le \ell \le n$,
$\mathbf{1}_\mu = \sum_{F} T_{u_F} \mathbf{1}_{\varpi_\ell + \mu}$ summed over all columns
$F \in B(\varpi_\ell)$ with $F \otimes (1, \dots, \ell(\mu))$ semistandard. -/
theorem oneLambdaFin_mu_eq_sum_uCol_mul {n ℓ : ℕ} {mu : Fin n → ℕ}
    (hmu : Antitone mu) (hlen : weightLen mu ≤ ℓ) (hℓ : ℓ ≤ n)
    [Fintype {F : Finset (Fin n) // F.card = ℓ ∧ ColPairSSYT F (hwCol n (weightLen mu))}] :
    oneLambdaFin (weightToInt mu) =
      ∑ F : {F : Finset (Fin n) // F.card = ℓ ∧ ColPairSSYT F (hwCol n (weightLen mu))},
        HeckeAlgebra.FiniteGL.Tw tUnit (uCol F.1) *
          oneLambdaFin (fundWeight n ℓ + weightToInt mu) := by
  let _ := Fintype.ofFinite (stabSubgroup (weightToInt mu))
  let _ := Fintype.ofFinite (stabSubgroup (fundWeight n ℓ + weightToInt mu))
  rw [oneLambdaFin_eq_sum (weightToInt mu)]
  rw [← Fintype.sum_equiv (stabSubgroupFactorEquiv hmu hlen hℓ)
    (fun p ↦ HeckeAlgebra.FiniteGL.Tw tUnit (uCol p.1.1 * p.2.1))
    (fun w ↦ HeckeAlgebra.FiniteGL.Tw tUnit w.1)
    (fun ⟨⟨_, _, _⟩, ⟨_, _⟩⟩ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ⟨F, hF, _⟩ _ ↦ ?_
  rw [oneLambdaFin_eq_sum (fundWeight n ℓ + weightToInt mu), Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨v, hv⟩ _ ↦ ?_
  have hu : uCol F ∈ minCosetReps (fundWeight n ℓ) := hF ▸ uCol_mem_minCosetReps F
  rw [stabSubgroup_add_fundWeight_eq_inf hmu] at hv
  have hlen_mul := length_mul_of_mem_minCosetReps (antitone_fundWeight n ℓ) hu hv.2
  exact (HeckeAlgebra.FiniteGL.Tw_mul_Tw hlen_mul).symm

private lemma parabolicColCoord_oneLambdaFin_aux {n ℓ : ℕ} {mu : Fin n → ℕ}
    (hmu : Antitone mu) (hlen : weightLen mu ≤ ℓ) (hℓ : ℓ ≤ n)
    {F : Finset (Fin n)} (hF : F.card = ℓ)
    [DecidablePred fun E : Finset (Fin n) ↦ ColPairSSYT E (hwCol n (weightLen mu))] :
    (parabolicColCoord ℓ F hF (oneLambdaFin (weightToInt mu)) : Hfin n) =
      if ColPairSSYT F (hwCol n (weightLen mu)) then
        oneLambdaFin (fundWeight n ℓ + weightToInt mu)
      else 0 := by
  let _ := Fintype.ofFinite
    {F : Finset (Fin n) // F.card = ℓ ∧ ColPairSSYT F (hwCol n (weightLen mu))}
  let c : Col n ℓ → HfinParabolic n ℓ := fun E ↦
    if ColPairSSYT E.1 (hwCol n (weightLen mu)) then
      ⟨oneLambdaFin (fundWeight n ℓ + weightToInt mu),
        oneLambdaFin_add_fundWeight_mem_HfinParabolic hmu⟩
    else 0
  have hdecomp :
      oneLambdaFin (weightToInt mu) =
        ∑ E : Col n ℓ, HeckeAlgebra.FiniteGL.Tw tUnit (uCol E.1) * (c E : Hfin n) := by
    rw [oneLambdaFin_mu_eq_sum_uCol_mul hmu hlen hℓ]
    have hsplit :
        (∑ E : Col n ℓ, HeckeAlgebra.FiniteGL.Tw tUnit (uCol E.1) * (c E : Hfin n)) =
          ∑ E ∈ Finset.univ.filter
            (fun E : Col n ℓ ↦ ColPairSSYT E.1 (hwCol n (weightLen mu))),
            HeckeAlgebra.FiniteGL.Tw tUnit (uCol E.1) *
              oneLambdaFin (fundWeight n ℓ + weightToInt mu) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun E _ ↦ ?_
      dsimp only [c]
      split_ifs <;> simp
    rw [hsplit]
    symm
    refine Finset.sum_bij (fun E hE ↦ ⟨E.1, E.2, (Finset.mem_filter.mp hE).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro ⟨E₁, _⟩ _ ⟨E₂, _⟩ _ h
      exact Subtype.ext (by simpa using congrArg Subtype.val h)
    · intro E _
      refine ⟨⟨E.1, E.2.1⟩, ?_, rfl⟩
      simp [E.2.2]
    · intro _ _; rfl
  have hcoord := hn_parabolic_decomp_unique hdecomp ⟨F, hF⟩
  have hval := congrArg Subtype.val hcoord
  simpa only [c, apply_ite Subtype.val, ZeroMemClass.coe_zero] using hval.symm

/-- Parabolic coordinate of $\mathbf{1}_\mu$ at a column $F$ of length $\ell$ with
$\ell(\mu) \le \ell \le n$ when $F \otimes (1, \dots, \ell(\mu))$ is semistandard. -/
theorem parabolicColCoord_oneLambdaFin_of_ssyt {n ℓ : ℕ} {mu : Fin n → ℕ}
    (hmu : Antitone mu) (hlen : weightLen mu ≤ ℓ) (hℓ : ℓ ≤ n)
    {F : Finset (Fin n)} (hF : F.card = ℓ)
    (hss : ColPairSSYT F (hwCol n (weightLen mu))) :
    (parabolicColCoord ℓ F hF (oneLambdaFin (weightToInt mu)) : Hfin n) =
      oneLambdaFin (fundWeight n ℓ + weightToInt mu) := by
  classical
  rw [parabolicColCoord_oneLambdaFin_aux hmu hlen hℓ hF, ite_eq_left hss]

/-- Parabolic coordinate of $\mathbf{1}_\mu$ at a column $F$ of length $\ell$ with
$\ell(\mu) \le \ell \le n$ vanishes when $F \otimes (1, \dots, \ell(\mu))$ is not semistandard. -/
theorem parabolicColCoord_oneLambdaFin_of_not_ssyt {n ℓ : ℕ} {mu : Fin n → ℕ}
    (hmu : Antitone mu) (hlen : weightLen mu ≤ ℓ) (hℓ : ℓ ≤ n)
    {F : Finset (Fin n)} (hF : F.card = ℓ)
    (hnot : ¬ ColPairSSYT F (hwCol n (weightLen mu))) :
    (parabolicColCoord ℓ F hF (oneLambdaFin (weightToInt mu)) : Hfin n) = 0 := by
  classical
  rw [parabolicColCoord_oneLambdaFin_aux hmu hlen hℓ hF, ite_eq_right hnot]

/-- Initial condition for highest-weight tableaux in `Hfin n`: for every antitone weight
$\lambda \in \mathbb{N}^n$, $\Psi_{T^0_\lambda} = \mathbf{1}_\lambda$. -/
theorem PsiFin_hwTableau {n : ℕ} (lam : Fin n → ℕ) (hlam : Antitone lam) :
    PsiFin (hwTableau lam hlam) = oneLambdaFin (weightToInt lam) := by
  suffices ∀ m : ℕ, ∀ (lam : Fin n → ℕ) (hlam : Antitone lam),
      (colLensOfWeight lam hlam).length = m →
      PsiFin (hwTableau lam hlam) = oneLambdaFin (weightToInt lam) by
    exact this (colLensOfWeight lam hlam).length lam hlam rfl
  intro m
  induction m with
  | zero =>
    intro lam hlam hlen
    have hnil : colLensOfWeight lam hlam = [] := List.eq_nil_of_length_eq_zero hlen
    have hlam0 : lam = 0 := (colLensOfWeight_eq_nil_iff hlam).mp hnil
    subst hlam0
    rw [hwTableau_zero, PsiFin_nil_eq_oneZeroFin, weightToInt_zero, oneLambdaFin_zero]
  | succ m ih =>
    intro lam hlam hlen
    set ℓ : ℕ := weightLen lam
    set mu : Fin n → ℕ := fun i ↦ lam i - 1
    have hmu : Antitone mu := fun i j hij ↦ Nat.sub_le_sub_right (hlam hij) 1
    have hℓn : ℓ ≤ n := weightLen_le lam
    have hlam_ne : lam ≠ 0 := by
      intro h0
      have hnil := (colLensOfWeight_eq_nil_iff hlam).mpr h0
      rw [hnil] at hlen
      simp at hlen
    have hℓ1 : 1 ≤ ℓ := by
      have hne : ℓ ≠ 0 := fun h ↦ hlam_ne (weightLen_eq_zero_iff.mp h)
      omega
    have hmu_len : weightLen mu ≤ ℓ := by
      change weightLen mu ≤ weightLen lam
      rw [weightLen_def, weightLen_def]
      refine Finset.card_le_card fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mu] at hi ⊢
      omega
    have hlam_eq : fundWeightNat n ℓ + mu = lam := by
      funext i
      simp only [Pi.add_apply, fundWeightNat_apply, mu]
      by_cases hi : i.1 < ℓ
      · have hpos : 0 < lam i := (lt_weightLen_iff hlam i).mp hi
        simp only [hi, ↓reduceIte]
        omega
      · have hzero : lam i = 0 := by
          by_contra hne
          exact hi ((lt_weightLen_iff hlam i).mpr (Nat.pos_of_ne_zero hne))
        simp only [hi, ↓reduceIte, hzero]
    have hsum_anti : Antitone (fundWeightNat n ℓ + mu) := hlam_eq.symm ▸ hlam
    have hcols := colLensOfWeight_add_fundWeight hℓ1 hℓn hmu hmu_len hsum_anti
    have hmu_cols : (colLensOfWeight mu hmu).length = m := by
      have hlen' : (colLensOfWeight (fundWeightNat n ℓ + mu) hsum_anti).length = m + 1 := by
        simpa [hlam_eq] using hlen
      rw [hcols, List.length_cons] at hlen'
      omega
    have hih : PsiFin (hwTableau mu hmu) = oneLambdaFin (weightToInt mu) := ih mu hmu hmu_cols
    have hhw : hwTableau lam hlam = hwCol n ℓ :: hwTableau mu hmu := by
      have h1 := hwTableau_add_fundWeight hℓ1 hℓn hmu hmu_len hsum_anti
      simpa [hlam_eq] using h1.symm
    have hss : ColPairSSYT (hwCol n ℓ) (hwCol n (weightLen mu)) := by
      rw [colPairSSYT_hwCol_iff (weightLen_le mu), card_hwCol hℓn]
      exact ⟨hmu_len, fun i hi ↦ (mem_hwCol n ℓ i).mpr (lt_of_lt_of_le hi hmu_len)⟩
    rw [hhw, PsiFin_eq_t_invTwInv_mul_parabolicCoord (card_hwCol hℓn), hih,
      parabolicColCoord_oneLambdaFin_of_ssyt hmu hmu_len hℓn (card_hwCol hℓn) hss,
      uCol_hwCol hℓn, CoxeterSystem.length_one, pow_zero, one_smul,
      HeckeAlgebra.FiniteGL.invTwInv_one, one_mul, ← weightToInt_fundWeightNat,
      ← weightToInt_add, hlam_eq]

/-- Initial condition for highest-weight tableaux in `H n`: for every antitone weight
$\lambda \in \mathbb{N}^n$, $\Psi_{T^0_\lambda} = \mathbf{1}_\lambda$. -/
theorem Psi_hwTableau {n : ℕ} (lam : Fin n → ℕ) (hlam : Antitone lam) :
    Psi (hwTableau lam hlam) = oneLambda (weightToInt lam) := by
  rw [Psi_def, PsiFin_hwTableau lam hlam, ofFinite_oneLambdaFin]

/-- Initial condition for a single column prepended to a highest-weight tableau in `Hfin n`:
if $F \in B(\varpi_\ell)$ with $\ell(\mu) \le \ell \le n$ and $F \otimes T^0_\mu$ is semistandard,
then $\Psi_{F \otimes T^0_\mu} = t^{\ell(u_F)} (T_{u_F^{-1}})^{-1} \mathbf{1}_{\varpi_\ell + \mu}$.
-/
theorem PsiFin_cons_hwTableau {n ℓ : ℕ} {mu : Fin n → ℕ} (hmu : Antitone mu)
    (hlen : weightLen mu ≤ ℓ) (hℓ : ℓ ≤ n) {F : Finset (Fin n)} (hF : F.card = ℓ)
    (hssyt : IsSemistandard (F :: hwTableau mu hmu)) :
    PsiFin (F :: hwTableau mu hmu) =
      tParam ^ (permCoxeterSystem n).length (uCol F) •
        HeckeAlgebra.FiniteGL.invTwInv tUnit (uCol F) *
        oneLambdaFin (fundWeight n ℓ + weightToInt mu) := by
  have hss : ColPairSSYT F (hwCol n (weightLen mu)) := by
    rw [colPairSSYT_hwCol_iff (weightLen_le mu)]
    exact (isSemistandard_cons_hwTableau_iff F hmu).mp hssyt
  rw [PsiFin_eq_t_invTwInv_mul_parabolicCoord hF, PsiFin_hwTableau mu hmu,
    parabolicColCoord_oneLambdaFin_of_ssyt hmu hlen hℓ hF hss]

/-- Initial condition for a single column prepended to a highest-weight tableau in `H n`:
if $F \in B(\varpi_\ell)$ with $\ell(\mu) \le \ell \le n$ and $F \otimes T^0_\mu$ is semistandard,
then $\Psi_{F \otimes T^0_\mu} = t^{\ell(u_F)} (T_{u_F^{-1}})^{-1} \mathbf{1}_{\varpi_\ell + \mu}$.
-/
theorem Psi_cons_hwTableau {n ℓ : ℕ} {mu : Fin n → ℕ} (hmu : Antitone mu)
    (hlen : weightLen mu ≤ ℓ) (hℓ : ℓ ≤ n) {F : Finset (Fin n)} (hF : F.card = ℓ)
    (hssyt : IsSemistandard (F :: hwTableau mu hmu)) :
    Psi (F :: hwTableau mu hmu) =
      tParam ^ (permCoxeterSystem n).length (uCol F) •
        HeckeAlgebra.AffineGL.invTwInv tUnit (uCol F) *
        oneLambda (fundWeight n ℓ + weightToInt mu) := by
  rw [Psi_def, PsiFin_cons_hwTableau hmu hlen hℓ hF hssyt, map_mul, map_smul,
    HeckeAlgebra.AffineGL.invTwInv_def, ofFinite_oneLambdaFin]

/-- Two-column highest-weight initial condition: when $1 \le a \le b \le n$, $|F| = b$, and
$F \otimes (1, \dots, a)$ is semistandard,
$\Psi_{F \otimes (1, \dots, a)} = t^{\ell(u_F)} (T_{u_F^{-1}})^{-1}
\mathbf{1}_{\varpi_b + \varpi_a}$. -/
theorem PsiFin_twoCol_hwCol {n a b : ℕ} (ha1 : 1 ≤ a) (hab : a ≤ b) (hbn : b ≤ n)
    {F : Finset (Fin n)} (hF : F.card = b) (hssyt : ColPairSSYT F (hwCol n a)) :
    PsiFin [F, hwCol n a] =
      tParam ^ (permCoxeterSystem n).length (uCol F) •
        HeckeAlgebra.FiniteGL.invTwInv tUnit (uCol F) *
        oneLambdaFin (fundWeight n b + fundWeight n a) := by
  have han : a ≤ n := hab.trans hbn
  have h0 : Antitone (0 : Fin n → ℕ) := fun _ _ _ ↦ le_rfl
  have hwa : hwTableau (fundWeightNat n a) (antitone_fundWeightNat n a) = [hwCol n a] := by
    have hadd := hwTableau_add_fundWeight ha1 han h0 (by simp)
      (show Antitone (fundWeightNat n a + 0) by simpa using antitone_fundWeightNat n a)
    simpa only [hwTableau_zero, add_zero] using hadd.symm
  have hlen : weightLen (fundWeightNat n a) ≤ b := by
    rw [weightLen_fundWeightNat, Nat.min_eq_left han]
    exact hab
  have hss : IsSemistandard (F :: hwTableau (fundWeightNat n a) (antitone_fundWeightNat n a)) := by
    rw [hwa, isSemistandard_cons_cons]
    exact ⟨hssyt, isSemistandard_singleton _⟩
  have hres := PsiFin_cons_hwTableau (antitone_fundWeightNat n a) hlen hbn hF hss
  rwa [hwa, weightToInt_fundWeightNat] at hres

/-- A column-strict filling of shape $\lambda$ whose columns are all highest weight coincides
with `hwTableau lam hlam`. -/
theorem eq_hwTableau_of_forall_hwCol {n : ℕ} {lam : Fin n → ℕ} (hlam : Antitone lam)
    {T : List (Finset (Fin n))} (hT : T.map Finset.card = colLensOfWeight lam hlam)
    (hhw : ∀ C ∈ T, C = hwCol n C.card) :
    T = hwTableau lam hlam := by
  rw [hwTableau_def, ← hT, List.map_map]
  have hid : T.map (hwCol n ∘ Finset.card) = T.map id :=
    List.map_congr_left fun C hC ↦ (hhw C hC).symm
  rw [hid, List.map_id]

/-- **Introduction Theorem**: for any dominant weight $\lambda \in \mathbb{N}^n$ and any
column-strict filling $T$ of shape $\lambda$, (a) if $T$ is not semistandard then $\Psi_T = 0$,
and (b) if $T$ is highest weight then $\Psi_T = \mathbf{1}_\lambda$. -/
theorem intro_theorem_Psi {n : ℕ} (lam : Fin n → ℕ) (hlam : Antitone lam)
    {T : List (Finset (Fin n))} (hT : T.map Finset.card = colLensOfWeight lam hlam) :
    (¬ IsSemistandard T → Psi T = 0) ∧
      ((∀ C ∈ T, C = hwCol n C.card) → Psi T = oneLambda (weightToInt lam)) := by
  refine ⟨fun hnot ↦ Psi_eq_zero_of_not_ssyt
    (isPartitionShape_of_map_card_eq_colLens hlam hT) hnot, fun hhw ↦ ?_⟩
  rw [eq_hwTableau_of_forall_hwCol hlam hT hhw]
  exact Psi_hwTableau lam hlam

end InitialConditions

/-! ### One-column recursions -/

section OneColumnRecursions

/-- Image of $t T_j^{-1} \in H_n$ under `AffineGL.ofFinite tUnit`. -/
theorem ofFinite_t_smul_invT {n : ℕ} (j : Fin (n - 1)) :
    HeckeAlgebra.AffineGL.ofFinite tUnit
        (tParam • (↑(HeckeAlgebra.FiniteGL.unitT tUnit j)⁻¹ : Hfin n)) =
      tParam • (↑(HeckeAlgebra.AffineGL.unitT tUnit j)⁻¹ : H n) := by
  rw [t_smul_invT_eq_fin, map_add, HeckeAlgebra.AffineGL.ofFinite_T, AlgHom.commutes,
    t_smul_invT_eq]

/-- Acting by $s_j$ on a column $E$ with $j \notin E$ preserves semistandardness of
$E \otimes T^0_\lambda$. -/
theorem isSemistandard_colAct_cons_hwTableau {n : ℕ} {lam : Fin n → ℕ} (hlam : Antitone lam)
    {E : Finset (Fin n)} (hssyt : IsSemistandard (E :: hwTableau lam hlam))
    {j : Fin (n - 1)} (h1 : strand j ∉ E) :
    IsSemistandard (colAct (transposition j) E :: hwTableau lam hlam) := by
  have hE := (isSemistandard_cons_hwTableau_iff E hlam).mp hssyt
  rw [isSemistandard_cons_hwTableau_iff, card_colAct]
  refine ⟨hE.1, fun i hi ↦ ?_⟩
  have hj : weightLen lam ≤ j.1 := by
    by_contra hlt
    exact h1 (hE.2 (strand j) (by simpa [val_strand] using not_le.mp hlt))
  have hne1 : i ≠ strand j := by
    intro h
    have hv := congrArg Fin.val h
    rw [val_strand] at hv
    omega
  have hne2 : i ≠ strandSucc j := by
    intro h
    have hv := congrArg Fin.val h
    rw [val_strandSucc] at hv
    omega
  rw [mem_colAct_transposition, transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  exact hE.2 i hi

/-- One-column recursion against $T^0_\lambda$ in `Hfin n`: if $E \otimes T^0_\lambda$ is
semistandard and $j \notin E$, $j + 1 \in E$, then
$\Psi_{E \otimes T^0_\lambda} = t T_j^{-1} \Psi_{s_j E \otimes T^0_\lambda}$. -/
theorem PsiFin_oneCol_hwTableau_rec {n : ℕ} {lam : Fin n → ℕ} (hlam : Antitone lam)
    {E : Finset (Fin n)} (hssyt : IsSemistandard (E :: hwTableau lam hlam))
    {j : Fin (n - 1)} (h1 : strand j ∉ E) (h2 : strandSucc j ∈ E) :
    PsiFin (E :: hwTableau lam hlam) =
      (tParam • (↑(HeckeAlgebra.FiniteGL.unitT tUnit j)⁻¹ : Hfin n)) *
        PsiFin (colAct (transposition j) E :: hwTableau lam hlam) := by
  have hElen : weightLen lam ≤ E.card := ((isSemistandard_cons_hwTableau_iff E hlam).mp hssyt).1
  have hEn : E.card ≤ n := by simpa using Finset.card_le_univ E
  have hssyt' := isSemistandard_colAct_cons_hwTableau hlam hssyt h1
  have hcard' : (colAct (transposition j) E).card = E.card := card_colAct (transposition j) E
  obtain ⟨hu, hlen⟩ := uCol_eq_transposition_mul_and_length h1 h2
  have hlen_add :
      (permCoxeterSystem n).length (transposition j * uCol (colAct (transposition j) E)) =
        (permCoxeterSystem n).length (transposition j) +
          (permCoxeterSystem n).length (uCol (colAct (transposition j) E)) := by
    rw [← hu, hlen, ← permCoxeterSystem_simple, CoxeterSystem.length_simple, add_comm]
  have hinv :
      HeckeAlgebra.FiniteGL.invTwInv tUnit (uCol E) =
        (↑(HeckeAlgebra.FiniteGL.unitT tUnit j)⁻¹ : Hfin n) *
          HeckeAlgebra.FiniteGL.invTwInv tUnit (uCol (colAct (transposition j) E)) := by
    rw [hu, HeckeAlgebra.FiniteGL.invTwInv_mul hlen_add, ← permCoxeterSystem_simple,
      HeckeAlgebra.FiniteGL.invTwInv_simple]
  rw [PsiFin_cons_hwTableau hlam hElen hEn rfl hssyt,
    PsiFin_cons_hwTableau hlam hElen hEn hcard' hssyt', hlen, hinv, pow_succ', mul_smul]
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
  rw [smul_comm]

/-- One-column recursion against $T^0_\lambda$ in `H n`: if $E \otimes T^0_\lambda$ is
semistandard and $j \notin E$, $j + 1 \in E$, then
$\Psi_{E \otimes T^0_\lambda} = t T_j^{-1} \Psi_{s_j E \otimes T^0_\lambda}$. -/
theorem Psi_oneCol_hwTableau_rec {n : ℕ} {lam : Fin n → ℕ} (hlam : Antitone lam)
    {E : Finset (Fin n)} (hssyt : IsSemistandard (E :: hwTableau lam hlam))
    {j : Fin (n - 1)} (h1 : strand j ∉ E) (h2 : strandSucc j ∈ E) :
    Psi (E :: hwTableau lam hlam) =
      (tParam • (↑(HeckeAlgebra.AffineGL.unitT tUnit j)⁻¹ : H n)) *
        Psi (colAct (transposition j) E :: hwTableau lam hlam) := by
  rw [Psi_def, PsiFin_oneCol_hwTableau_rec hlam hssyt h1 h2, map_mul, ofFinite_t_smul_invT,
    ofFinite_PsiFin]

/-- Single-column recursion in `Hfin n`: if $s_j E \le E$, then
$\Psi_E = t T_j^{-1} \Psi_{s_j E}$. -/
theorem PsiFin_oneCol_rec {n : ℕ} {E : Finset (Fin n)} {j : Fin (n - 1)}
    (hle : Equiv.Perm.ColLE (colAct (transposition j) E) E) :
    PsiFin [E] =
      (tParam • (↑(HeckeAlgebra.FiniteGL.unitT tUnit j)⁻¹ : Hfin n)) *
        PsiFin [colAct (transposition j) E] := by
  by_cases heq : colAct (transposition j) E = E
  · have hcomm_all := transposition_mul_uCol_of_eq heq
    set k : Fin (n - 1) := ⟨((uCol E)⁻¹ (strand j)).1, uCol_inv_strand_lt_pred_of_eq heq⟩
    obtain ⟨hcomm, hk_gen, hk_stab⟩ := hcomm_all
    have hlen_rhs :
        (permCoxeterSystem n).length (uCol E * transposition k) =
          (permCoxeterSystem n).length (uCol E) +
            (permCoxeterSystem n).length (transposition k) :=
      length_mul_of_mem_minCosetReps (antitone_fundWeight n E.card)
        (uCol_mem_minCosetReps E) hk_stab
    have hlen_lhs :
        (permCoxeterSystem n).length (transposition j * uCol E) =
          (permCoxeterSystem n).length (transposition j) +
            (permCoxeterSystem n).length (uCol E) := by
      rw [hcomm, hlen_rhs, ← permCoxeterSystem_simple, ← permCoxeterSystem_simple,
        CoxeterSystem.length_simple, CoxeterSystem.length_simple, add_comm]
    have hinv_comm :
        (↑(HeckeAlgebra.FiniteGL.unitT tUnit j)⁻¹ : Hfin n) *
            HeckeAlgebra.FiniteGL.invTwInv tUnit (uCol E) =
          HeckeAlgebra.FiniteGL.invTwInv tUnit (uCol E) *
            (↑(HeckeAlgebra.FiniteGL.unitT tUnit k)⁻¹ : Hfin n) := by
      calc (↑(HeckeAlgebra.FiniteGL.unitT tUnit j)⁻¹ : Hfin n) *
              HeckeAlgebra.FiniteGL.invTwInv tUnit (uCol E)
          = HeckeAlgebra.FiniteGL.invTwInv tUnit (transposition j) *
              HeckeAlgebra.FiniteGL.invTwInv tUnit (uCol E) := by
            rw [← permCoxeterSystem_simple, HeckeAlgebra.FiniteGL.invTwInv_simple]
        _ = HeckeAlgebra.FiniteGL.invTwInv tUnit (transposition j * uCol E) :=
            (HeckeAlgebra.FiniteGL.invTwInv_mul hlen_lhs).symm
        _ = HeckeAlgebra.FiniteGL.invTwInv tUnit (uCol E * transposition k) := by rw [hcomm]
        _ = HeckeAlgebra.FiniteGL.invTwInv tUnit (uCol E) *
              HeckeAlgebra.FiniteGL.invTwInv tUnit (transposition k) :=
            HeckeAlgebra.FiniteGL.invTwInv_mul hlen_rhs
        _ = HeckeAlgebra.FiniteGL.invTwInv tUnit (uCol E) *
              (↑(HeckeAlgebra.FiniteGL.unitT tUnit k)⁻¹ : Hfin n) := by
            rw [← permCoxeterSystem_simple, HeckeAlgebra.FiniteGL.invTwInv_simple]
    have hpar_fix :
        (tParam • (↑(HeckeAlgebra.FiniteGL.unitT tUnit k)⁻¹ : Hfin n)) *
            oneLambdaFin (fundWeight n E.card) =
          oneLambdaFin (fundWeight n E.card) := by
      rw [oneLambdaFin_fundWeight_eq_parabolicSymm, ← val_tUnit]
      exact HeckeAlgebra.FiniteGL.t_smul_invT_mul_parabolicSymm hk_gen
    rw [heq, PsiFin_singleton]
    calc tParam ^ (permCoxeterSystem n).length (uCol E) •
            HeckeAlgebra.FiniteGL.invTwInv tUnit (uCol E) *
            oneLambdaFin (fundWeight n E.card)
        = tParam ^ (permCoxeterSystem n).length (uCol E) •
            (HeckeAlgebra.FiniteGL.invTwInv tUnit (uCol E) *
              ((tParam • (↑(HeckeAlgebra.FiniteGL.unitT tUnit k)⁻¹ : Hfin n)) *
                oneLambdaFin (fundWeight n E.card))) := by rw [hpar_fix, smul_mul_assoc]
      _ = tParam ^ (permCoxeterSystem n).length (uCol E) •
            (tParam • ((HeckeAlgebra.FiniteGL.invTwInv tUnit (uCol E) *
              (↑(HeckeAlgebra.FiniteGL.unitT tUnit k)⁻¹ : Hfin n)) *
              oneLambdaFin (fundWeight n E.card))) := by
            simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
      _ = (tParam • (↑(HeckeAlgebra.FiniteGL.unitT tUnit j)⁻¹ : Hfin n)) *
            (tParam ^ (permCoxeterSystem n).length (uCol E) •
              HeckeAlgebra.FiniteGL.invTwInv tUnit (uCol E) *
              oneLambdaFin (fundWeight n E.card)) := by
            rw [← hinv_comm]
            simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
  · obtain ⟨h1, h2⟩ := colAct_transposition_lt_iff.mp ⟨hle, heq⟩
    have h0 : Antitone (0 : Fin n → ℕ) := fun _ _ _ ↦ le_rfl
    have hrec := PsiFin_oneCol_hwTableau_rec h0 (E := E)
      (by rw [hwTableau_zero]; exact isSemistandard_singleton E) h1 h2
    simpa only [hwTableau_zero] using hrec

/-- Single-column recursion in `H n`: if $s_j E \le E$, then
$\Psi_E = t T_j^{-1} \Psi_{s_j E}$. -/
theorem Psi_oneCol_rec {n : ℕ} {E : Finset (Fin n)} {j : Fin (n - 1)}
    (hle : Equiv.Perm.ColLE (colAct (transposition j) E) E) :
    Psi [E] =
      (tParam • (↑(HeckeAlgebra.AffineGL.unitT tUnit j)⁻¹ : H n)) *
        Psi [colAct (transposition j) E] := by
  rw [Psi_def, PsiFin_oneCol_rec hle, map_mul, ofFinite_t_smul_invT, ofFinite_PsiFin]

end OneColumnRecursions

/-! ### Fundamental lemma (`TXPsi`) -/

section FundamentalLemma

/-- Every column sign $\sigma^j_C$ takes values in $\{1, -1\}$. -/
theorem colSign_eq_one_or_neg_one {n : ℕ} (j : Fin (n - 1)) (C : Finset (Fin n)) :
    colSign j C = 1 ∨ colSign j C = -1 := by
  rw [colSign_def]
  split_ifs <;> simp

/-- The finite Hecke coefficient $f_{D, K}$ arising from left multiplication of
$\sum_{C \in B(\varpi_\ell)} X^{\vec{C}} \Psi_{C \otimes K}$ by $t T_j^{-1}$. -/
noncomputable def fCoeff {n : ℕ} (j : Fin (n - 1)) (D : Finset (Fin n))
    (K : List (Finset (Fin n))) : Hfin n :=
  if colSign j D = 1 then
    (tParam • (↑(HeckeAlgebra.FiniteGL.unitT tUnit j)⁻¹ : Hfin n)) *
      PsiFin (colAct (transposition j) D :: K)
  else
    HeckeAlgebra.FiniteGL.T tUnit j * PsiFin (colAct (transposition j) D :: K) +
      (1 - tParam) • PsiFin (D :: K)

theorem fCoeff_def {n : ℕ} (j : Fin (n - 1)) (D : Finset (Fin n)) (K : List (Finset (Fin n))) :
    fCoeff j D K =
      if colSign j D = 1 then
        (tParam • (↑(HeckeAlgebra.FiniteGL.unitT tUnit j)⁻¹ : Hfin n)) *
          PsiFin (colAct (transposition j) D :: K)
      else
        HeckeAlgebra.FiniteGL.T tUnit j * PsiFin (colAct (transposition j) D :: K) +
          (1 - tParam) • PsiFin (D :: K) :=
  (rfl)

/-- The finite Hecke coefficient $g_{D, K}$ arising from left multiplication of
$\sum_{C \in B(\varpi_\ell)} X^{\vec{C}} \Psi_{C \otimes K}$ by $T_j$. -/
noncomputable def gCoeff {n : ℕ} (j : Fin (n - 1)) (D : Finset (Fin n))
    (K : List (Finset (Fin n))) : Hfin n :=
  if colSign j D = 1 then
    (tParam • (↑(HeckeAlgebra.FiniteGL.unitT tUnit j)⁻¹ : Hfin n)) *
      PsiFin (colAct (transposition j) D :: K) -
      (1 - tParam) • PsiFin (D :: K)
  else
    HeckeAlgebra.FiniteGL.T tUnit j * PsiFin (colAct (transposition j) D :: K)

theorem gCoeff_def {n : ℕ} (j : Fin (n - 1)) (D : Finset (Fin n)) (K : List (Finset (Fin n))) :
    gCoeff j D K =
      if colSign j D = 1 then
        (tParam • (↑(HeckeAlgebra.FiniteGL.unitT tUnit j)⁻¹ : Hfin n)) *
          PsiFin (colAct (transposition j) D :: K) -
          (1 - tParam) • PsiFin (D :: K)
      else
        HeckeAlgebra.FiniteGL.T tUnit j * PsiFin (colAct (transposition j) D :: K) :=
  (rfl)

theorem fCoeff_of_colSign_eq_one {n : ℕ} {j : Fin (n - 1)} {D : Finset (Fin n)}
    (h : colSign j D = 1) (K : List (Finset (Fin n))) :
    fCoeff j D K =
      (tParam • (↑(HeckeAlgebra.FiniteGL.unitT tUnit j)⁻¹ : Hfin n)) *
        PsiFin (colAct (transposition j) D :: K) := by
  rw [fCoeff_def, ite_eq_left h]

theorem fCoeff_of_colSign_eq_neg_one {n : ℕ} {j : Fin (n - 1)} {D : Finset (Fin n)}
    (h : colSign j D = -1) (K : List (Finset (Fin n))) :
    fCoeff j D K =
      HeckeAlgebra.FiniteGL.T tUnit j * PsiFin (colAct (transposition j) D :: K) +
        (1 - tParam) • PsiFin (D :: K) := by
  rw [fCoeff_def, ite_eq_right (by omega)]

theorem gCoeff_of_colSign_eq_one {n : ℕ} {j : Fin (n - 1)} {D : Finset (Fin n)}
    (h : colSign j D = 1) (K : List (Finset (Fin n))) :
    gCoeff j D K =
      (tParam • (↑(HeckeAlgebra.FiniteGL.unitT tUnit j)⁻¹ : Hfin n)) *
        PsiFin (colAct (transposition j) D :: K) -
        (1 - tParam) • PsiFin (D :: K) := by
  rw [gCoeff_def, ite_eq_left h]

theorem gCoeff_of_colSign_eq_neg_one {n : ℕ} {j : Fin (n - 1)} {D : Finset (Fin n)}
    (h : colSign j D = -1) (K : List (Finset (Fin n))) :
    gCoeff j D K =
      HeckeAlgebra.FiniteGL.T tUnit j * PsiFin (colAct (transposition j) D :: K) := by
  rw [gCoeff_def, ite_eq_right (by omega)]

/-- Evaluation of `fCoeff` when $s_j D \le D$. -/
theorem fCoeff_of_le {n : ℕ} {j : Fin (n - 1)} {D : Finset (Fin n)}
    (h : Equiv.Perm.ColLE (colAct (transposition j) D) D) (K : List (Finset (Fin n))) :
    fCoeff j D K =
      (tParam • (↑(HeckeAlgebra.FiniteGL.unitT tUnit j)⁻¹ : Hfin n)) *
        PsiFin (colAct (transposition j) D :: K) :=
  fCoeff_of_colSign_eq_one ((colSign_eq_one_iff_le j D).mpr h) K

/-- Evaluation of `fCoeff` when $D \le s_j D$ (consistent at $s_j D = D$ via
$t T_j^{-1} = T_j + 1 - t$). -/
theorem fCoeff_of_ge {n : ℕ} {j : Fin (n - 1)} {D : Finset (Fin n)}
    (h : Equiv.Perm.ColLE D (colAct (transposition j) D)) (K : List (Finset (Fin n))) :
    fCoeff j D K =
      HeckeAlgebra.FiniteGL.T tUnit j * PsiFin (colAct (transposition j) D :: K) +
        (1 - tParam) • PsiFin (D :: K) := by
  rw [fCoeff_def]
  split_ifs with h1
  · have hle := (colSign_eq_one_iff_le j D).mp h1
    have heq : colAct (transposition j) D = D := hle.antisymm h
    rw [heq, t_smul_invT_eq_fin, add_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  · rfl

/-- Evaluation of `gCoeff` when $s_j D \le D$. -/
theorem gCoeff_of_le {n : ℕ} {j : Fin (n - 1)} {D : Finset (Fin n)}
    (h : Equiv.Perm.ColLE (colAct (transposition j) D) D) (K : List (Finset (Fin n))) :
    gCoeff j D K =
      (tParam • (↑(HeckeAlgebra.FiniteGL.unitT tUnit j)⁻¹ : Hfin n)) *
        PsiFin (colAct (transposition j) D :: K) -
        (1 - tParam) • PsiFin (D :: K) :=
  gCoeff_of_colSign_eq_one ((colSign_eq_one_iff_le j D).mpr h) K

/-- Evaluation of `gCoeff` when $D \le s_j D$ (consistent at $s_j D = D$ via
$t T_j^{-1} - (1 - t) = T_j$). -/
theorem gCoeff_of_ge {n : ℕ} {j : Fin (n - 1)} {D : Finset (Fin n)}
    (h : Equiv.Perm.ColLE D (colAct (transposition j) D)) (K : List (Finset (Fin n))) :
    gCoeff j D K =
      HeckeAlgebra.FiniteGL.T tUnit j * PsiFin (colAct (transposition j) D :: K) := by
  rw [gCoeff_def]
  split_ifs with h1
  · have hle := (colSign_eq_one_iff_le j D).mp h1
    have heq : colAct (transposition j) D = D := hle.antisymm h
    rw [heq, t_smul_invT_eq_fin, add_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      add_sub_cancel_right]
  · rfl

/-- Exact algebraic relation between `fCoeff` and `gCoeff`:
$f_{D, K} = g_{D, K} + (1 - t) \Psi_{D \otimes K}$. -/
theorem fCoeff_eq_gCoeff_add {n : ℕ} (j : Fin (n - 1)) (D : Finset (Fin n))
    (K : List (Finset (Fin n))) :
    fCoeff j D K = gCoeff j D K + (1 - tParam) • PsiFin (D :: K) := by
  rw [fCoeff_def, gCoeff_def]
  split_ifs <;> abel

private def colActEquiv {n ℓ : ℕ} (j : Fin (n - 1)) : Col n ℓ ≃ Col n ℓ where
  toFun C := ⟨colAct (transposition j) C.1, by rw [card_colAct]; exact C.2⟩
  invFun C := ⟨colAct (transposition j) C.1, by rw [card_colAct]; exact C.2⟩
  left_inv C := Subtype.ext (colAct_transposition_involutive j C.1)
  right_inv C := Subtype.ext (colAct_transposition_involutive j C.1)

private lemma permActWeight_transposition_colVec {n : ℕ} (j : Fin (n - 1)) (C : Finset (Fin n)) :
    HeckeAlgebra.permActWeight (transposition j) (colVec C) =
      colVec (colAct (transposition j) C) := by
  funext i
  rw [HeckeAlgebra.permActWeight_apply, colVec_colAct]

private lemma T_mul_Xpow_colVec_mul_Psi {n : ℕ} (j : Fin (n - 1)) (C : Finset (Fin n))
    (K : List (Finset (Fin n))) :
    HeckeAlgebra.AffineGL.T tUnit j *
        (HeckeAlgebra.AffineGL.Xpow tUnit (colVec C) * Psi (C :: K)) =
      HeckeAlgebra.AffineGL.Xpow tUnit (colVec (colAct (transposition j) C)) *
        HeckeAlgebra.AffineGL.ofFinite tUnit
          (if strand j ∈ C ∧ strandSucc j ∉ C then
            (tParam • (↑(HeckeAlgebra.FiniteGL.unitT tUnit j)⁻¹ : Hfin n)) * PsiFin (C :: K)
          else
            HeckeAlgebra.FiniteGL.T tUnit j * PsiFin (C :: K)) +
      HeckeAlgebra.AffineGL.Xpow tUnit (colVec C) *
        HeckeAlgebra.AffineGL.ofFinite tUnit
          (if strand j ∉ C ∧ strandSucc j ∈ C then
            (tParam - 1) • PsiFin (C :: K)
          else 0) := by
  rw [← mul_assoc]
  by_cases h1 : strand j ∈ C <;> by_cases h2 : strandSucc j ∈ C
  · have hdot : HeckeAlgebra.weightDot (colVec C) (HeckeAlgebra.simpleRoot j) = 0 :=
      (weightDot_colVec_simpleRoot_eq_zero_iff C j).mpr (by simp [h1, h2])
    have heq : colAct (transposition j) C = C := colAct_transposition_eq_self_of_mem h1 h2
    simp only [h1, h2, not_true_eq_false, and_false, false_and, ↓reduceIte, map_zero, mul_zero,
      add_zero, heq, T_mul_Xpow_of_dot_zero hdot, mul_assoc, Psi_def, map_mul,
      HeckeAlgebra.AffineGL.ofFinite_T]
  · have hdot : HeckeAlgebra.weightDot (colVec C) (HeckeAlgebra.simpleRoot j) = 1 :=
      (weightDot_colVec_simpleRoot_eq_one_iff C j).mpr ⟨h1, h2⟩
    simp only [h1, h2, not_false_eq_true, and_self, not_true_eq_false, ↓reduceIte, map_zero,
      mul_zero, add_zero, HeckeAlgebra.AffineGL.T_mul_Xpow_of_weightDot_eq_one hdot,
      permActWeight_transposition_colVec, val_tUnit, mul_assoc, Psi_def, map_mul,
      ofFinite_t_smul_invT]
  · have hdot : HeckeAlgebra.weightDot (colVec C) (HeckeAlgebra.simpleRoot j) = -1 :=
      (weightDot_colVec_simpleRoot_eq_neg_one_iff C j).mpr ⟨h1, h2⟩
    simp only [h1, h2, false_and, not_false_eq_true, and_self, ↓reduceIte,
      HeckeAlgebra.AffineGL.T_mul_Xpow_of_weightDot_eq_neg_one hdot,
      permActWeight_transposition_colVec, val_tUnit, add_mul, smul_mul_assoc, mul_assoc,
      Psi_def, map_mul, HeckeAlgebra.AffineGL.ofFinite_T, map_smul, mul_smul_comm]
  · have hdot : HeckeAlgebra.weightDot (colVec C) (HeckeAlgebra.simpleRoot j) = 0 :=
      (weightDot_colVec_simpleRoot_eq_zero_iff C j).mpr (by simp [h1, h2])
    have heq : colAct (transposition j) C = C := colAct_transposition_eq_self_of_notMem h1 h2
    simp only [h1, h2, false_and, and_false, ↓reduceIte, map_zero, mul_zero, add_zero, heq,
      T_mul_Xpow_of_dot_zero hdot, mul_assoc, Psi_def, map_mul,
      HeckeAlgebra.AffineGL.ofFinite_T]

/-- Commuting $T_j$ past $\sum_{C \in B(\varpi_\ell)} X^{\vec{C}} \Psi_{C \otimes K}$ yields
the finite Hecke coefficients `gCoeff j D K`. -/
theorem T_mul_sum_Xpow_Psi {n ℓ : ℕ} (j : Fin (n - 1)) (K : List (Finset (Fin n))) :
    HeckeAlgebra.AffineGL.T tUnit j *
        (∑ C : {C : Finset (Fin n) // C.card = ℓ},
          HeckeAlgebra.AffineGL.Xpow tUnit (colVec C.1) * Psi (C.1 :: K)) =
      ∑ D : {D : Finset (Fin n) // D.card = ℓ},
        HeckeAlgebra.AffineGL.Xpow tUnit (colVec D.1) *
          HeckeAlgebra.AffineGL.ofFinite tUnit (gCoeff j D.1 K) := by
  rw [Finset.mul_sum]
  have hsplit :
      (∑ C : Col n ℓ,
        HeckeAlgebra.AffineGL.T tUnit j *
          (HeckeAlgebra.AffineGL.Xpow tUnit (colVec C.1) * Psi (C.1 :: K))) =
        (∑ C : Col n ℓ,
          HeckeAlgebra.AffineGL.Xpow tUnit (colVec (colActEquiv j C).1) *
            HeckeAlgebra.AffineGL.ofFinite tUnit
              (if strand j ∈ C.1 ∧ strandSucc j ∉ C.1 then
                (tParam • (↑(HeckeAlgebra.FiniteGL.unitT tUnit j)⁻¹ : Hfin n)) *
                  PsiFin (C.1 :: K)
              else
                HeckeAlgebra.FiniteGL.T tUnit j * PsiFin (C.1 :: K))) +
        (∑ C : Col n ℓ,
          HeckeAlgebra.AffineGL.Xpow tUnit (colVec C.1) *
            HeckeAlgebra.AffineGL.ofFinite tUnit
              (if strand j ∉ C.1 ∧ strandSucc j ∈ C.1 then
                (tParam - 1) • PsiFin (C.1 :: K)
              else 0)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun C _ ↦ T_mul_Xpow_colVec_mul_Psi j C.1 K
  rw [hsplit]
  have hreindex :
      (∑ C : Col n ℓ,
        HeckeAlgebra.AffineGL.Xpow tUnit (colVec (colActEquiv j C).1) *
          HeckeAlgebra.AffineGL.ofFinite tUnit
            (if strand j ∈ C.1 ∧ strandSucc j ∉ C.1 then
              (tParam • (↑(HeckeAlgebra.FiniteGL.unitT tUnit j)⁻¹ : Hfin n)) *
                PsiFin (C.1 :: K)
            else
              HeckeAlgebra.FiniteGL.T tUnit j * PsiFin (C.1 :: K))) =
      ∑ D : Col n ℓ,
        HeckeAlgebra.AffineGL.Xpow tUnit (colVec D.1) *
          HeckeAlgebra.AffineGL.ofFinite tUnit
            (if strand j ∉ D.1 ∧ strandSucc j ∈ D.1 then
              (tParam • (↑(HeckeAlgebra.FiniteGL.unitT tUnit j)⁻¹ : Hfin n)) *
                PsiFin (colAct (transposition j) D.1 :: K)
            else
              HeckeAlgebra.FiniteGL.T tUnit j *
                PsiFin (colAct (transposition j) D.1 :: K)) := by
    refine Fintype.sum_equiv (colActEquiv j) _ _ fun C ↦ ?_
    have hinv : colAct (transposition j) (colActEquiv j C).1 = C.1 :=
      colAct_transposition_involutive j C.1
    have hiff :
        (strand j ∈ C.1 ∧ strandSucc j ∉ C.1) ↔
          (strand j ∉ (colActEquiv j C).1 ∧ strandSucc j ∈ (colActEquiv j C).1) := by
      simp only [colActEquiv, Equiv.coe_fn_mk, mem_colAct_transposition,
        transposition_apply_strand, transposition_apply_strandSucc, and_comm]
    simp only [hinv, hiff]
  rw [hreindex, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  rw [← mul_add, ← map_add]
  congr 2
  by_cases h1 : strand j ∈ D.1 <;> by_cases h2 : strandSucc j ∈ D.1
  · have hge : Equiv.Perm.ColLE D.1 (colAct (transposition j) D.1) := by
      rw [colAct_transposition_eq_self_of_mem h1 h2]
    rw [gCoeff_of_ge hge]
    simp [h1, h2]
  · have hge : Equiv.Perm.ColLE D.1 (colAct (transposition j) D.1) :=
      (colAct_transposition_gt_iff.mpr ⟨h1, h2⟩).1
    rw [gCoeff_of_ge hge]
    simp [h1, h2]
  · have hle : Equiv.Perm.ColLE (colAct (transposition j) D.1) D.1 :=
      (colAct_transposition_lt_iff.mpr ⟨h1, h2⟩).1
    rw [gCoeff_of_le hle]
    simp only [h1, h2, not_false_eq_true, and_self, ↓reduceIte]
    have hneg : (tParam - 1 : LaurentZ) = -(1 - tParam) := by ring
    rw [hneg, neg_smul]
    abel
  · have hge : Equiv.Perm.ColLE D.1 (colAct (transposition j) D.1) := by
      rw [colAct_transposition_eq_self_of_notMem h1 h2]
    rw [gCoeff_of_ge hge]
    simp [h1, h2]

/-- Commuting $t T_j^{-1}$ past $\sum_{C \in B(\varpi_\ell)} X^{\vec{C}} \Psi_{C \otimes K}$
yields the finite Hecke coefficients `fCoeff j D K`. -/
theorem t_invT_mul_sum_Xpow_Psi {n ℓ : ℕ} (j : Fin (n - 1)) (K : List (Finset (Fin n))) :
    (tParam • (↑(HeckeAlgebra.AffineGL.unitT tUnit j)⁻¹ : H n)) *
        (∑ C : {C : Finset (Fin n) // C.card = ℓ},
          HeckeAlgebra.AffineGL.Xpow tUnit (colVec C.1) * Psi (C.1 :: K)) =
      ∑ D : {D : Finset (Fin n) // D.card = ℓ},
        HeckeAlgebra.AffineGL.Xpow tUnit (colVec D.1) *
          HeckeAlgebra.AffineGL.ofFinite tUnit (fCoeff j D.1 K) := by
  rw [t_smul_invT_eq j, add_mul, T_mul_sum_Xpow_Psi j K, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  rw [fCoeff_eq_gCoeff_add j D.1 K, map_add, mul_add, map_smul, mul_smul_comm, ofFinite_PsiFin]

/-- Extracting the $X^{\vec{F}}$-coefficient of $t T_j^{-1} \Psi_K X^{\varpi_{|F|}}$ gives
`fCoeff j F K`. -/
theorem laurentCoord_t_invT_mul_Psi_mul_Xpow {n : ℕ} (j : Fin (n - 1))
    (F : Finset (Fin n)) (K : List (Finset (Fin n))) :
    HeckeAlgebra.AffineGL.laurentCoord tUnit (colVec F)
        ((tParam • (↑(HeckeAlgebra.AffineGL.unitT tUnit j)⁻¹ : H n)) *
          (Psi K * HeckeAlgebra.AffineGL.Xpow tUnit (fundWeight n F.card))) =
      fCoeff j F K := by
  have hF : F.card ≤ n := by simpa using Finset.card_le_univ F
  rw [Psi_mul_Xpow_fundWeight hF K, t_invT_mul_sum_Xpow_Psi j K]
  exact laurentCoord_sum_Xpow_colVec_mul_ofFinite (fun D : Col n F.card ↦ fCoeff j D.1 K) ⟨F, rfl⟩

/-- Extracting the $X^{\vec{F}}$-coefficient of $T_j \Psi_K X^{\varpi_{|F|}}$ gives
`gCoeff j F K`. -/
theorem laurentCoord_T_mul_Psi_mul_Xpow {n : ℕ} (j : Fin (n - 1))
    (F : Finset (Fin n)) (K : List (Finset (Fin n))) :
    HeckeAlgebra.AffineGL.laurentCoord tUnit (colVec F)
        (HeckeAlgebra.AffineGL.T tUnit j *
          (Psi K * HeckeAlgebra.AffineGL.Xpow tUnit (fundWeight n F.card))) =
      gCoeff j F K := by
  have hF : F.card ≤ n := by simpa using Finset.card_le_univ F
  rw [Psi_mul_Xpow_fundWeight hF K, T_mul_sum_Xpow_Psi j K]
  exact laurentCoord_sum_Xpow_colVec_mul_ofFinite (fun D : Col n F.card ↦ gCoeff j D.1 K) ⟨F, rfl⟩

end FundamentalLemma

/-! ### Two-column recursions -/

section TwoColumnRecursions

/-- Unified `fCoeff` form of the two-column recursion against $T^0_\mu$: if $E \otimes T^0_\mu$
is semistandard and $j \notin E$, $j + 1 \in E$, then
$\Psi_{F \otimes E \otimes T^0_\mu} = f_{F, s_j E \otimes T^0_\mu}$. -/
theorem PsiFin_twoCol_hwTableau_rec_eq_fCoeff {n : ℕ} {mu : Fin n → ℕ} (hmu : Antitone mu)
    {E : Finset (Fin n)} (F : Finset (Fin n))
    (hssyt : IsSemistandard (E :: hwTableau mu hmu))
    {j : Fin (n - 1)} (h1 : strand j ∉ E) (h2 : strandSucc j ∈ E) :
    PsiFin (F :: E :: hwTableau mu hmu) =
      fCoeff j F (colAct (transposition j) E :: hwTableau mu hmu) := by
  rw [← laurentCoord_Psi_mul_Xpow_fundWeight (E :: hwTableau mu hmu) F,
    Psi_oneCol_hwTableau_rec hmu hssyt h1 h2, mul_assoc,
    laurentCoord_t_invT_mul_Psi_mul_Xpow]

/-- Two-column recursion against $T^0_\mu$: if $E \otimes T^0_\mu$ is semistandard and
$j \notin E$, $j + 1 \in E$, then $\Psi_{F \otimes E \otimes T^0_\mu}$ satisfies the two-branch
recursion according to whether $s_j F \le F$ or $F \le s_j F$. -/
theorem PsiFin_twoCol_hwTableau_rec {n : ℕ} {mu : Fin n → ℕ} (hmu : Antitone mu)
    {E : Finset (Fin n)} (F : Finset (Fin n))
    (hssyt : IsSemistandard (E :: hwTableau mu hmu))
    {j : Fin (n - 1)} (h1 : strand j ∉ E) (h2 : strandSucc j ∈ E) :
    (Equiv.Perm.ColLE (colAct (transposition j) F) F →
      PsiFin (F :: E :: hwTableau mu hmu) =
        (tParam • (↑(HeckeAlgebra.FiniteGL.unitT tUnit j)⁻¹ : Hfin n)) *
          PsiFin (colAct (transposition j) F ::
            colAct (transposition j) E :: hwTableau mu hmu)) ∧
    (Equiv.Perm.ColLE F (colAct (transposition j) F) →
      PsiFin (F :: E :: hwTableau mu hmu) =
        HeckeAlgebra.FiniteGL.T tUnit j *
          PsiFin (colAct (transposition j) F ::
            colAct (transposition j) E :: hwTableau mu hmu) +
          (1 - tParam) •
            PsiFin (F :: colAct (transposition j) E :: hwTableau mu hmu)) := by
  have hf := PsiFin_twoCol_hwTableau_rec_eq_fCoeff hmu F hssyt h1 h2
  exact ⟨fun hle ↦ by rw [hf, fCoeff_of_le hle], fun hge ↦ by rw [hf, fCoeff_of_ge hge]⟩

/-- Unified `fCoeff` form of the two-column recursion without a tail: if $s_j E \le E$, then
$\Psi_{F \otimes E} = f_{F, [s_j E]}$ without assuming $F \otimes E$ is semistandard. -/
theorem PsiFin_twoCol_rec_eq_fCoeff {n : ℕ} {E : Finset (Fin n)} (F : Finset (Fin n))
    {j : Fin (n - 1)} (hle : Equiv.Perm.ColLE (colAct (transposition j) E) E) :
    PsiFin [F, E] = fCoeff j F [colAct (transposition j) E] := by
  rw [← laurentCoord_Psi_mul_Xpow_fundWeight [E] F, Psi_oneCol_rec hle, mul_assoc,
    laurentCoord_t_invT_mul_Psi_mul_Xpow]

/-- Two-column recursion without a tail: if $s_j E \le E$, then for any column $F$ (without
requiring $F \otimes E$ to be semistandard), $\Psi_{F \otimes E}$ satisfies the two-branch
recursion according to whether $s_j F \le F$ or $F \le s_j F$. -/
theorem PsiFin_twoCol_rec {n : ℕ} {E : Finset (Fin n)} (F : Finset (Fin n))
    {j : Fin (n - 1)} (hle : Equiv.Perm.ColLE (colAct (transposition j) E) E) :
    (Equiv.Perm.ColLE (colAct (transposition j) F) F →
      PsiFin [F, E] =
        (tParam • (↑(HeckeAlgebra.FiniteGL.unitT tUnit j)⁻¹ : Hfin n)) *
          PsiFin [colAct (transposition j) F, colAct (transposition j) E]) ∧
    (Equiv.Perm.ColLE F (colAct (transposition j) F) →
      PsiFin [F, E] =
        HeckeAlgebra.FiniteGL.T tUnit j *
          PsiFin [colAct (transposition j) F, colAct (transposition j) E] +
          (1 - tParam) • PsiFin [F, colAct (transposition j) E]) := by
  have hf := PsiFin_twoCol_rec_eq_fCoeff F hle
  exact ⟨fun hF ↦ by rw [hf, fCoeff_of_le hF], fun hF ↦ by rw [hf, fCoeff_of_ge hF]⟩

/-- The $s_j F \le F$ branch of `PsiFin_twoCol_rec`. -/
theorem PsiFin_twoCol_rec_of_le {n : ℕ} {E F : Finset (Fin n)} {j : Fin (n - 1)}
    (hE : Equiv.Perm.ColLE (colAct (transposition j) E) E)
    (hF : Equiv.Perm.ColLE (colAct (transposition j) F) F) :
    PsiFin [F, E] =
      (tParam • (↑(HeckeAlgebra.FiniteGL.unitT tUnit j)⁻¹ : Hfin n)) *
        PsiFin [colAct (transposition j) F, colAct (transposition j) E] :=
  (PsiFin_twoCol_rec F hE).1 hF

/-- The $F \le s_j F$ branch of `PsiFin_twoCol_rec`. -/
theorem PsiFin_twoCol_rec_of_ge {n : ℕ} {E F : Finset (Fin n)} {j : Fin (n - 1)}
    (hE : Equiv.Perm.ColLE (colAct (transposition j) E) E)
    (hF : Equiv.Perm.ColLE F (colAct (transposition j) F)) :
    PsiFin [F, E] =
      HeckeAlgebra.FiniteGL.T tUnit j *
        PsiFin [colAct (transposition j) F, colAct (transposition j) E] +
        (1 - tParam) • PsiFin [F, colAct (transposition j) E] :=
  (PsiFin_twoCol_rec F hE).2 hF

end TwoColumnRecursions

/-! ### General $r$-column recursion -/

section GeneralRColRecursion

/-- The 1-indexed column $C_k$ counted from the right of a left-to-right filling
$T = [C_r, \dots, C_1]$, defaulting to $\emptyset$ out of range. -/
def colFromRight {n : ℕ} (T : List (Finset (Fin n))) (k : ℕ) : Finset (Fin n) :=
  T.getD (T.length - k) ∅

theorem colFromRight_def {n : ℕ} (T : List (Finset (Fin n))) (k : ℕ) :
    colFromRight T k = T.getD (T.length - k) ∅ :=
  (rfl)

/-- For $1 \le k \le |T|$, `colFromRight T k` equals `T[T.length - k]`. -/
theorem colFromRight_eq_getElem {n : ℕ} (T : List (Finset (Fin n))) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ T.length) :
    colFromRight T k = T[T.length - k]'(by omega) := by
  rw [colFromRight_def, List.getD_eq_getElem]

/-- For a nonempty filling $T$, `colFromRight T 1` is the rightmost column
$C_1 = T.\mathrm{getLast}$. -/
@[simp]
theorem colFromRight_one {n : ℕ} {T : List (Finset (Fin n))} (hT : T ≠ []) :
    colFromRight T 1 = T.getLast hT := by
  have hlen : 1 ≤ T.length := Nat.one_le_iff_ne_zero.mpr (List.length_pos_iff.mpr hT).ne'
  rw [colFromRight_eq_getElem T le_rfl hlen, List.getLast_eq_getElem]

/-- For a nonempty filling $T$, `colFromRight T T.length` is the leftmost column
$C_r = T.\mathrm{head}$. -/
@[simp]
theorem colFromRight_length {n : ℕ} {T : List (Finset (Fin n))} (hT : T ≠ []) :
    colFromRight T T.length = T.head hT := by
  have hlen : 1 ≤ T.length := Nat.one_le_iff_ne_zero.mpr (List.length_pos_iff.mpr hT).ne'
  rw [colFromRight_eq_getElem T hlen le_rfl]
  simp [List.head_eq_getElem]

/-- Prepending a leftmost column $C$ leaves `colFromRight` unchanged for $1 \le k \le |S|$. -/
theorem colFromRight_cons_of_le {n : ℕ} (C : Finset (Fin n)) (S : List (Finset (Fin n)))
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ S.length) :
    colFromRight (C :: S) k = colFromRight S k := by
  rw [colFromRight_eq_getElem (C :: S) hk1 (by simp; omega),
    colFromRight_eq_getElem S hk1 hk2]
  have hidx : (C :: S).length - k = (S.length - k) + 1 := by simp; omega
  simp only [hidx, List.getElem_cons_succ]

/-- The leftmost column of `C :: S` is `colFromRight (C :: S) (S.length + 1) = C`. -/
@[simp]
theorem colFromRight_cons_succ_length {n : ℕ} (C : Finset (Fin n)) (S : List (Finset (Fin n))) :
    colFromRight (C :: S) (S.length + 1) = C := by
  have h : (C :: S).length = S.length + 1 := List.length_cons
  rw [← h, colFromRight_length (List.cons_ne_nil C S), List.head_cons]

/-- The set of sign-change indices $\{1 \le k < r \mid \sigma^j_{C_k} \sigma^j_{C_{k+1}} = -1\}$
for a left-to-right filling $T = [C_r, \dots, C_1]$. -/
def signChangeIndices {n : ℕ} (j : Fin (n - 1)) (T : List (Finset (Fin n))) : Finset ℕ :=
  (Finset.Ico 1 T.length).filter fun k ↦
    colSign j (colFromRight T k) * colSign j (colFromRight T (k + 1)) = -1

theorem signChangeIndices_def {n : ℕ} (j : Fin (n - 1)) (T : List (Finset (Fin n))) :
    signChangeIndices j T =
      (Finset.Ico 1 T.length).filter fun k ↦
        colSign j (colFromRight T k) * colSign j (colFromRight T (k + 1)) = -1 :=
  (rfl)

@[simp]
theorem mem_signChangeIndices_iff {n : ℕ} {j : Fin (n - 1)} {T : List (Finset (Fin n))} {k : ℕ} :
    k ∈ signChangeIndices j T ↔
      1 ≤ k ∧ k < T.length ∧
        colSign j (colFromRight T k) * colSign j (colFromRight T (k + 1)) = -1 := by
  simp [signChangeIndices_def, Finset.mem_filter, Finset.mem_Ico, and_assoc]

@[simp]
theorem signChangeIndices_nil {n : ℕ} (j : Fin (n - 1)) :
    signChangeIndices j ([] : List (Finset (Fin n))) = ∅ := by
  simp [signChangeIndices_def]

@[simp]
theorem signChangeIndices_singleton {n : ℕ} (j : Fin (n - 1)) (C : Finset (Fin n)) :
    signChangeIndices j [C] = ∅ := by
  simp [signChangeIndices_def]

/-- `S.length` never belongs to `signChangeIndices j S`. -/
theorem notMem_signChangeIndices_self {n : ℕ} (j : Fin (n - 1)) (S : List (Finset (Fin n))) :
    S.length ∉ signChangeIndices j S := by
  simp

/-- Prepending a leftmost column $C$ to a nonempty filling $S$ inserts `S.length` into
`signChangeIndices` precisely when $\sigma^j_{S.\mathrm{head}} \sigma^j_C = -1$. -/
theorem signChangeIndices_cons {n : ℕ} (j : Fin (n - 1)) (C : Finset (Fin n))
    {S : List (Finset (Fin n))} (hS : S ≠ []) :
    signChangeIndices j (C :: S) =
      if colSign j (S.head hS) * colSign j C = -1 then
        insert S.length (signChangeIndices j S)
      else
        signChangeIndices j S := by
  have hSpos : 1 ≤ S.length := Nat.one_le_iff_ne_zero.mpr (List.length_pos_iff.mpr hS).ne'
  ext k
  split_ifs with hchg
  · simp only [mem_signChangeIndices_iff, Finset.mem_insert, List.length_cons]
    constructor
    · rintro ⟨hk1, hklt, hprod⟩
      by_cases hkeq : k = S.length
      · exact Or.inl hkeq
      · refine Or.inr ⟨hk1, by omega, ?_⟩
        rw [colFromRight_cons_of_le C S hk1 (by omega),
          colFromRight_cons_of_le C S (by omega) (by omega)] at hprod
        exact hprod
    · rintro (rfl | ⟨hk1, hklt, hprod⟩)
      · refine ⟨hSpos, Nat.lt_succ_self S.length, ?_⟩
        rw [colFromRight_cons_of_le C S hSpos le_rfl, colFromRight_length hS,
          colFromRight_cons_succ_length]
        exact hchg
      · refine ⟨hk1, by omega, ?_⟩
        rw [colFromRight_cons_of_le C S hk1 (by omega),
          colFromRight_cons_of_le C S (by omega) (by omega)]
        exact hprod
  · simp only [mem_signChangeIndices_iff, List.length_cons]
    constructor
    · rintro ⟨hk1, hklt, hprod⟩
      have hne : k ≠ S.length := by
        rintro rfl
        rw [colFromRight_cons_of_le C S hSpos le_rfl, colFromRight_length hS,
          colFromRight_cons_succ_length] at hprod
        exact hchg hprod
      refine ⟨hk1, by omega, ?_⟩
      rw [colFromRight_cons_of_le C S hk1 (by omega),
        colFromRight_cons_of_le C S (by omega) (by omega)] at hprod
      exact hprod
    · rintro ⟨hk1, hklt, hprod⟩
      refine ⟨hk1, by omega, ?_⟩
      rw [colFromRight_cons_of_le C S hk1 (by omega),
        colFromRight_cons_of_le C S (by omega) (by omega)]
      exact hprod

/-- When $\sigma^j_{S.\mathrm{head}} = \sigma^j_C$, prepending $C$ introduces no new sign
changes. -/
theorem signChangeIndices_cons_of_eq {n : ℕ} (j : Fin (n - 1)) (C : Finset (Fin n))
    {S : List (Finset (Fin n))} (hS : S ≠ []) (h : colSign j (S.head hS) = colSign j C) :
    signChangeIndices j (C :: S) = signChangeIndices j S := by
  rw [signChangeIndices_cons j C hS, h, colSign_mul_self, ite_eq_right (by decide)]

/-- When $\sigma^j_{S.\mathrm{head}} \sigma^j_C = -1$, prepending $C$ inserts `S.length` as a
new sign-change index. -/
theorem signChangeIndices_cons_of_neg_one {n : ℕ} (j : Fin (n - 1)) (C : Finset (Fin n))
    {S : List (Finset (Fin n))} (hS : S ≠ [])
    (h : colSign j (S.head hS) * colSign j C = -1) :
    signChangeIndices j (C :: S) = insert S.length (signChangeIndices j S) := by
  rw [signChangeIndices_cons j C hS, ite_eq_left h]

/-- General $r$-column sign-change recursion in `Hfin n`: for any nonempty filling
$T = [C_r, \dots, C_1]$ and antitone $\mu \in \mathbb{N}^n$ such that $C_1 \otimes T^0_\mu$ is
semistandard and $j \notin C_1$, $j + 1 \in C_1$, $\Psi_{T \otimes T^0_\mu}$ expands in terms of
$\Omega^j_r(T)$ and the sign-change indices of $T$. -/
theorem PsiFin_rec_rcols {n : ℕ} {T : List (Finset (Fin n))} (hTne : T ≠ [])
    {mu : Fin n → ℕ} (hmu : Antitone mu)
    (hlast : IsSemistandard (T.getLast hTne :: hwTableau mu hmu))
    {j : Fin (n - 1)} (h1 : strand j ∉ T.getLast hTne) (h2 : strandSucc j ∈ T.getLast hTne) :
    PsiFin (T ++ hwTableau mu hmu) =
      (if colSign j (T.head hTne) = -1 then HeckeAlgebra.FiniteGL.T tUnit j
        else tParam • (↑(HeckeAlgebra.FiniteGL.unitT tUnit j)⁻¹ : Hfin n)) *
        PsiFin (omegaAct j T.length T ++ hwTableau mu hmu) +
      ∑ k ∈ signChangeIndices j T,
        ((colSign j (colFromRight T k) : LaurentZ) * (1 - tParam)) •
          PsiFin (omegaAct j k T ++ hwTableau mu hmu) := by
  induction T with
  | nil => exact absurd rfl hTne
  | cons C S ih =>
    by_cases hSne : S = []
    · subst hSne
      have h1' : strand j ∉ C := by simpa using h1
      have h2' : strandSucc j ∈ C := by simpa using h2
      have hlast' : IsSemistandard (C :: hwTableau mu hmu) := by simpa using hlast
      have hsig : colSign j C ≠ -1 := fun h ↦ h1' ((colSign_eq_neg_one_iff j C).mp h).1
      rw [omegaAct_length, List.map_singleton, List.head_cons, ite_eq_right hsig,
        signChangeIndices_singleton, Finset.sum_empty, add_zero, List.cons_append,
        List.nil_append, List.cons_append, List.nil_append]
      exact PsiFin_oneCol_hwTableau_rec hmu hlast' h1' h2'
    · have hgetLast : (C :: S).getLast hTne = S.getLast hSne := List.getLast_cons hSne
      have hlast_S : IsSemistandard (S.getLast hSne :: hwTableau mu hmu) := hgetLast ▸ hlast
      have h1_S : strand j ∉ S.getLast hSne := hgetLast ▸ h1
      have h2_S : strandSucc j ∈ S.getLast hSne := hgetLast ▸ h2
      have hih := ih hSne hlast_S h1_S h2_S
      have hih_H :
          Psi (S ++ hwTableau mu hmu) =
            (if colSign j (S.head hSne) = -1 then HeckeAlgebra.AffineGL.T tUnit j
              else tParam • (↑(HeckeAlgebra.AffineGL.unitT tUnit j)⁻¹ : H n)) *
              Psi (omegaAct j S.length S ++ hwTableau mu hmu) +
            ∑ k ∈ signChangeIndices j S,
              ((colSign j (colFromRight S k) : LaurentZ) * (1 - tParam)) •
                Psi (omegaAct j k S ++ hwTableau mu hmu) := by
        rw [Psi_def, hih, map_add, map_mul, map_sum, ofFinite_PsiFin]
        congr 1
        · split_ifs
          · rw [HeckeAlgebra.AffineGL.ofFinite_T]
          · rw [ofFinite_t_smul_invT]
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_smul, ofFinite_PsiFin]
      have hcoord :
          PsiFin ((C :: S) ++ hwTableau mu hmu) =
            HeckeAlgebra.AffineGL.laurentCoord tUnit (colVec C)
              ((if colSign j (S.head hSne) = -1 then HeckeAlgebra.AffineGL.T tUnit j
                else tParam • (↑(HeckeAlgebra.AffineGL.unitT tUnit j)⁻¹ : H n)) *
                (Psi (omegaAct j S.length S ++ hwTableau mu hmu) *
                  HeckeAlgebra.AffineGL.Xpow tUnit (fundWeight n C.card))) +
            ∑ k ∈ signChangeIndices j S,
              ((colSign j (colFromRight S k) : LaurentZ) * (1 - tParam)) •
                PsiFin (omegaAct j k (C :: S) ++ hwTableau mu hmu) := by
        rw [List.cons_append, ← laurentCoord_Psi_mul_Xpow_fundWeight (S ++ hwTableau mu hmu) C,
          hih_H, add_mul, map_add, mul_assoc, Finset.sum_mul, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hklt : k < S.length := (mem_signChangeIndices_iff.mp hk).2.1
        rw [smul_mul_assoc, map_smul, laurentCoord_Psi_mul_Xpow_fundWeight,
          ← List.cons_append, ← omegaAct_cons_of_le j C (le_of_lt hklt)]
      have hsum_congr :
          (∑ k ∈ signChangeIndices j S,
            ((colSign j (colFromRight S k) : LaurentZ) * (1 - tParam)) •
              PsiFin (omegaAct j k (C :: S) ++ hwTableau mu hmu)) =
          ∑ k ∈ signChangeIndices j S,
            ((colSign j (colFromRight (C :: S) k) : LaurentZ) * (1 - tParam)) •
              PsiFin (omegaAct j k (C :: S) ++ hwTableau mu hmu) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk' := mem_signChangeIndices_iff.mp hk
        rw [colFromRight_cons_of_le C S hk'.1 (le_of_lt hk'.2.1)]
      have hSpos : 1 ≤ S.length := Nat.one_le_iff_ne_zero.mpr (List.length_pos_iff.mpr hSne).ne'
      have hcol_S : colFromRight (C :: S) S.length = S.head hSne := by
        rw [colFromRight_cons_of_le C S hSpos le_rfl, colFromRight_length hSne]
      rw [hcoord, hsum_congr, List.head_cons, List.length_cons, omegaAct_cons_succ_length,
        List.cons_append]
      rcases colSign_eq_one_or_neg_one j (S.head hSne) with hS1 | hSm1 <;>
        rcases colSign_eq_one_or_neg_one j C with hC1 | hCm1
      · -- Case 1a: σ_r = 1, σ_{r+1} = 1
        have hchg : colSign j (S.head hSne) = colSign j C := hS1.trans hC1.symm
        rw [ite_eq_right (by omega), laurentCoord_t_invT_mul_Psi_mul_Xpow,
          fCoeff_of_colSign_eq_one hC1, signChangeIndices_cons_of_eq j C hSne hchg,
          ite_eq_right (by omega)]
      · -- Case 1b: σ_r = 1, σ_{r+1} = -1
        have hchg : colSign j (S.head hSne) * colSign j C = -1 := by rw [hS1, hCm1]; ring
        rw [ite_eq_right (by omega), laurentCoord_t_invT_mul_Psi_mul_Xpow,
          fCoeff_of_colSign_eq_neg_one hCm1, signChangeIndices_cons_of_neg_one j C hSne hchg,
          Finset.sum_insert (notMem_signChangeIndices_self j S), hcol_S, hS1, ite_eq_left hCm1,
          omegaAct_cons_of_le j C le_rfl, List.cons_append, Int.cast_one, one_mul, add_assoc]
      · -- Case 2a: σ_r = -1, σ_{r+1} = 1
        have hchg : colSign j (S.head hSne) * colSign j C = -1 := by rw [hSm1, hC1]; ring
        rw [ite_eq_left hSm1, laurentCoord_T_mul_Psi_mul_Xpow, gCoeff_of_colSign_eq_one hC1,
          signChangeIndices_cons_of_neg_one j C hSne hchg,
          Finset.sum_insert (notMem_signChangeIndices_self j S), hcol_S, hSm1,
          ite_eq_right (by omega), omegaAct_cons_of_le j C le_rfl, List.cons_append,
          Int.cast_neg, Int.cast_one, neg_one_mul, neg_smul, sub_eq_add_neg, add_assoc]
      · -- Case 2b: σ_r = -1, σ_{r+1} = -1
        have hchg : colSign j (S.head hSne) = colSign j C := hSm1.trans hCm1.symm
        rw [ite_eq_left hSm1, laurentCoord_T_mul_Psi_mul_Xpow, gCoeff_of_colSign_eq_neg_one hCm1,
          signChangeIndices_cons_of_eq j C hSne hchg, ite_eq_left hCm1]

/-- Corollary of `PsiFin_rec_rcols` under the hypothesis that $T \otimes T^0_\mu$ is
semistandard. -/
theorem PsiFin_rec_rcols_of_isSemistandard {n : ℕ} {T : List (Finset (Fin n))} (hTne : T ≠ [])
    {mu : Fin n → ℕ} (hmu : Antitone mu)
    (hssyt : IsSemistandard (T ++ hwTableau mu hmu))
    {j : Fin (n - 1)} (h1 : strand j ∉ T.getLast hTne) (h2 : strandSucc j ∈ T.getLast hTne) :
    PsiFin (T ++ hwTableau mu hmu) =
      (if colSign j (T.head hTne) = -1 then HeckeAlgebra.FiniteGL.T tUnit j
        else tParam • (↑(HeckeAlgebra.FiniteGL.unitT tUnit j)⁻¹ : Hfin n)) *
        PsiFin (omegaAct j T.length T ++ hwTableau mu hmu) +
      ∑ k ∈ signChangeIndices j T,
        ((colSign j (colFromRight T k) : LaurentZ) * (1 - tParam)) •
          PsiFin (omegaAct j k T ++ hwTableau mu hmu) := by
  have hlast : IsSemistandard (T.getLast hTne :: hwTableau mu hmu) := by
    have happ := (isSemistandard_append_iff T (hwTableau mu hmu)).mp hssyt
    have hcons : T.getLast hTne :: hwTableau mu hmu = [T.getLast hTne] ++ hwTableau mu hmu := rfl
    rw [hcons, isSemistandard_append_iff]
    refine ⟨isSemistandard_singleton _, happ.2.1, fun F hF E hE ↦ ?_⟩
    rw [List.mem_singleton.mp hF]
    exact happ.2.2 (T.getLast hTne) (List.getLast_mem hTne) E hE
  exact PsiFin_rec_rcols hTne hmu hlast h1 h2

/-- Specialization of `PsiFin_rec_rcols` to $\mu = 0$ (no highest-weight tail). -/
theorem PsiFin_rec_rcols_nil {n : ℕ} {T : List (Finset (Fin n))} (hTne : T ≠ [])
    {j : Fin (n - 1)} (h1 : strand j ∉ T.getLast hTne) (h2 : strandSucc j ∈ T.getLast hTne) :
    PsiFin T =
      (if colSign j (T.head hTne) = -1 then HeckeAlgebra.FiniteGL.T tUnit j
        else tParam • (↑(HeckeAlgebra.FiniteGL.unitT tUnit j)⁻¹ : Hfin n)) *
        PsiFin (omegaAct j T.length T) +
      ∑ k ∈ signChangeIndices j T,
        ((colSign j (colFromRight T k) : LaurentZ) * (1 - tParam)) •
          PsiFin (omegaAct j k T) := by
  have h0 : Antitone (0 : Fin n → ℕ) := fun _ _ _ ↦ le_rfl
  have hrec := PsiFin_rec_rcols hTne h0
    (by rw [hwTableau_zero]; exact isSemistandard_singleton _) h1 h2
  simpa only [hwTableau_zero, List.append_nil] using hrec

/-- Affine Hecke algebra ($H$) form of `PsiFin_rec_rcols`. -/
theorem Psi_rec_rcols {n : ℕ} {T : List (Finset (Fin n))} (hTne : T ≠ [])
    {mu : Fin n → ℕ} (hmu : Antitone mu)
    (hlast : IsSemistandard (T.getLast hTne :: hwTableau mu hmu))
    {j : Fin (n - 1)} (h1 : strand j ∉ T.getLast hTne) (h2 : strandSucc j ∈ T.getLast hTne) :
    Psi (T ++ hwTableau mu hmu) =
      (if colSign j (T.head hTne) = -1 then HeckeAlgebra.AffineGL.T tUnit j
        else tParam • (↑(HeckeAlgebra.AffineGL.unitT tUnit j)⁻¹ : H n)) *
        Psi (omegaAct j T.length T ++ hwTableau mu hmu) +
      ∑ k ∈ signChangeIndices j T,
        ((colSign j (colFromRight T k) : LaurentZ) * (1 - tParam)) •
          Psi (omegaAct j k T ++ hwTableau mu hmu) := by
  rw [Psi_def, PsiFin_rec_rcols hTne hmu hlast h1 h2, map_add, map_mul, map_sum, ofFinite_PsiFin]
  congr 1
  · split_ifs
    · rw [HeckeAlgebra.AffineGL.ofFinite_T]
    · rw [ofFinite_t_smul_invT]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, ofFinite_PsiFin]

/-- Combined characterization of $\Psi_T$ in `Hfin n`: (a) vanishing on non-semistandard fillings,
(b) highest-weight evaluation $\Psi_{T^0_\lambda} = \mathbf{1}_\lambda$, and (c) the general
$r$-column sign-change recursion for $\Psi_{T \otimes T^0_\mu}$. -/
theorem theorem_Psirecrcols {n : ℕ} {T : List (Finset (Fin n))} (hshape : IsPartitionShape T) :
    (¬ IsSemistandard T → PsiFin T = 0) ∧
    (∀ (lam : Fin n → ℕ) (hlam : Antitone lam),
      T.map Finset.card = colLensOfWeight lam hlam →
      (∀ C ∈ T, C = hwCol n C.card) →
      PsiFin T = oneLambdaFin (weightToInt lam)) ∧
    (∀ (hTne : T ≠ []) (mu : Fin n → ℕ) (hmu : Antitone mu),
      IsSemistandard (T ++ hwTableau mu hmu) →
      ∀ (j : Fin (n - 1)), strand j ∉ T.getLast hTne → strandSucc j ∈ T.getLast hTne →
      PsiFin (T ++ hwTableau mu hmu) =
        (if colSign j (T.head hTne) = -1 then HeckeAlgebra.FiniteGL.T tUnit j
          else tParam • (↑(HeckeAlgebra.FiniteGL.unitT tUnit j)⁻¹ : Hfin n)) *
          PsiFin (omegaAct j T.length T ++ hwTableau mu hmu) +
        ∑ k ∈ signChangeIndices j T,
          ((colSign j (colFromRight T k) : LaurentZ) * (1 - tParam)) •
            PsiFin (omegaAct j k T ++ hwTableau mu hmu)) := by
  refine ⟨fun hnot ↦ PsiFin_eq_zero_of_not_ssyt hshape hnot, ?_, ?_⟩
  · intro lam hlam hT hhw
    rw [eq_hwTableau_of_forall_hwCol hlam hT hhw]
    exact PsiFin_hwTableau lam hlam
  · intro hTne mu hmu hssyt j h1 h2
    exact PsiFin_rec_rcols_of_isSemistandard hTne hmu hssyt h1 h2

end GeneralRColRecursion

end Papers.arxiv_2407_14652

end
