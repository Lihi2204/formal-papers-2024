module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hilgart, "On split families of Thue
   equations with linear recurrence sequences as factors", arXiv:2406.01111,
   https://arxiv.org/abs/2406.01111. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01111.OrderRegulatorBound
public import Papers.arxiv_2406_01111.RegulatorBounds

/-!
# Order Regulator and Unit Subgroup Index for $K_n = \mathbb{Q}(\alpha^{(0)})$

This module specializes Theorem 7 (`pohst_heuberger_order_regulator_bound`) to the equation order
$\mathcal{O}_n = \mathbb{Z}[\alpha^{(0)}]$ of the totally real number field
$K_n = \mathbb{Q}(\alpha^{(0)})$ (`main.tex:305–334`):

1. **Equation order $\mathcal{O}_n = \mathbb{Z}[\alpha^{(0)}]$ (`orderAlpha`, `discr_orderAlpha`)**:
   constructing $\mathcal{O}_n$ as a `NumberFieldOrder (F.FieldK n)` whose discriminant equals the
   polynomial discriminant $\mathrm{disc}(f_n(X, 1))$.
2. **Corollary 8 (`cor_regulatorbound`)**: bounding
   $\mathrm{disc}(f_n(X, 1)) \gg |\delta_{d-1}|^{2n}$ from Corollary 4 (`cor_rootbounds_sub`) and
   deducing $R_{\mathcal{O}_n} = \Omega(n)$.
3. **Lemma 9 (`lem_regNindex`, `lem_regNindex_subgroup`)**: constructing the independent units
   $\eta_j^{(0)}(n) = \alpha^{(0)} - G_j(n) \in \mathcal{O}_n^\times$ (`etaUnit`), proving
   $R_{G_n} = \Theta(n^{d-1})$ and the torsion-quotient index bound, and identifying
   $\mu(K_n) = \langle -1 \rangle \le \mathcal{O}_n^\times$ via the real embedding
   `realEmbeddingK` to deduce $I_n = [\mathcal{O}_n^\times : G_n] = O(n^{d-2})$ for
   $G_n = \langle -1, \eta_0^{(0)}, \dots, \eta_{d-2}^{(0)} \rangle$.
-/

public section

open Filter Module NumberField NumberField.InfinitePlace NumberField.Units
open Polynomial TauCeti.GlobalNumberFields TauCeti.NumberField TauCeti.NumberField.Units
open scoped BigOperators NumberField

namespace Papers.arxiv_2406_01111

/-- In a totally real number field $K$, the number of infinite places equals $[K : \mathbb{Q}]$. -/
theorem card_infinitePlace_of_isTotallyReal (K : Type*) [Field K] [NumberField K]
    [IsTotallyReal K] : Fintype.card (InfinitePlace K) = Module.finrank ℚ K := by
  classical
  rw [IsTotallyReal.finrank K, nrRealPlaces]
  exact (Fintype.card_of_subtype Finset.univ fun w ↦
    ⟨fun _ ↦ IsTotallyReal.isReal w, fun _ ↦ Finset.mem_univ w⟩).symm

private theorem mem_adjoin_int_iff_coe {K : Type*} [Field K]
    (α y : 𝓞 K) :
    y ∈ Algebra.adjoin ℤ ({α} : Set (𝓞 K)) ↔ (y : K) ∈ Algebra.adjoin ℤ ({(α : K)} : Set K) := by
  constructor
  · intro hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      rcases Set.mem_singleton_iff.mp hx with rfl
      exact Algebra.subset_adjoin (Set.mem_singleton _)
    | algebraMap r => exact Subalgebra.algebraMap_mem _ r
    | add _ _ _ _ ih1 ih2 => exact Subalgebra.add_mem _ ih1 ih2
    | mul _ _ _ _ ih1 ih2 => exact Subalgebra.mul_mem _ ih1 ih2
  · intro hy
    have hsub : Subalgebra.map (IsScalarTower.toAlgHom ℤ (𝓞 K) K)
        (Algebra.adjoin ℤ ({α} : Set (𝓞 K))) =
        Algebra.adjoin ℤ ({(α : K)} : Set K) := by
      rw [AlgHom.map_adjoin, Set.image_singleton]
      rfl
    rw [← hsub] at hy
    rcases hy with ⟨z, hz, hzy⟩
    have hzy' : z = y := Subtype.ext hzy
    rwa [← hzy']

namespace SplitRecurrenceFamily

variable {d : ℕ} (F : SplitRecurrenceFamily d)

/-- The canonical generator $\alpha = \text{AdjoinRoot.root}(f_n(X, 1)) \in K_n$. -/
@[expose] noncomputable def alphaGen (n : ℕ) : F.FieldK n :=
  AdjoinRoot.root (F.polyQ n)

theorem alphaGen_def (n : ℕ) :
    F.alphaGen n = AdjoinRoot.root (F.polyQ n) := rfl

/-- $\alpha \in K_n$ is an algebraic integer. -/
theorem isIntegral_alphaGen (n : ℕ) : IsIntegral ℤ (F.alphaGen n) := by
  have hd := F.hd
  refine ⟨thueSplitUnivar d F.G n, thueSplitUnivar_monic (by omega) F.G n, ?_⟩
  have hev := AdjoinRoot.eval₂_root (F.polyQ n)
  conv_lhs at hev =>
    arg 3
    change (thueSplitUnivar d F.G n).map (Int.castRingHom ℚ)
  rw [Polynomial.eval₂_map] at hev
  have hmap : (AdjoinRoot.of (F.polyQ n)).comp (Int.castRingHom ℚ) =
      algebraMap ℤ (F.FieldK n) := Subsingleton.elim _ _
  exact (congrArg (fun f ↦ Polynomial.eval₂ f (AdjoinRoot.root (F.polyQ n))
    (thueSplitUnivar d F.G n)) hmap).symm.trans hev

/-- $\mathbb{Q}(\alpha) = K_n$. -/
theorem adjoin_alphaGen_eq_top (n : ℕ) :
    Algebra.adjoin ℚ ({F.alphaGen n} : Set (F.FieldK n)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    refine Subalgebra.sum_mem _ fun k _ ↦ ?_
    refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ?_
    exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) k

/-- $\alpha$ packaged as an `IntegralPrimitiveElement (F.FieldK n)` for
$n \ge \text{rootThreshold}$. -/
noncomputable def alphaPrimElem {n : ℕ} (hn : F.rootThreshold ≤ n) :
    have : Fact (Irreducible (F.polyQ n)) := ⟨F.irreducible_polyQ hn⟩
    IntegralPrimitiveElement (F.FieldK n) :=
  ⟨⟨F.alphaGen n, F.isIntegral_alphaGen n⟩, F.adjoin_alphaGen_eq_top n⟩

/-- The order $\mathcal{O}_n = \mathbb{Z}[\alpha^{(0)}]$ of $K_n = \mathbb{Q}(\alpha^{(0)})$. -/
@[expose] noncomputable def orderAlpha {n : ℕ} (hn : F.rootThreshold ≤ n) :
    have : Fact (Irreducible (F.polyQ n)) := ⟨F.irreducible_polyQ hn⟩
    NumberFieldOrder (F.FieldK n) := by
  have : Fact (Irreducible (F.polyQ n)) := ⟨F.irreducible_polyQ hn⟩
  let pb := Algebra.adjoin.powerBasis' (F.isIntegral_alphaGen n)
  exact
    { toSubalgebra := Algebra.adjoin ℤ {F.alphaGen n}
      finite := Module.Finite.of_basis pb.basis
      spans := by
        rw [eq_top_iff]
        intro x _
        induction x using AdjoinRoot.induction_on with
        | ih p =>
          rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
          refine Submodule.sum_mem _ fun k _ ↦ ?_
          rw [← Algebra.smul_def]
          refine Submodule.smul_mem _ (p.coeff k) (Submodule.subset_span ?_)
          exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) k }

theorem orderAlpha_def {n : ℕ} (hn : F.rootThreshold ≤ n) :
    have : Fact (Irreducible (F.polyQ n)) := ⟨F.irreducible_polyQ hn⟩
    (F.orderAlpha hn).toSubalgebra = Algebra.adjoin ℤ {F.alphaGen n} := rfl

/-- The discriminant of $\mathcal{O}_n = \mathbb{Z}[\alpha]$ equals the polynomial discriminant
$\mathrm{disc}(f_n(X, 1))$. -/
theorem discr_orderAlpha {n : ℕ} (hn : F.rootThreshold ≤ n) :
    have : Fact (Irreducible (F.polyQ n)) := ⟨F.irreducible_polyQ hn⟩
    (F.orderAlpha hn).discr = (thueSplitUnivar d F.G n).discr := by
  dsimp only
  have : Fact (Irreducible (F.polyQ n)) := ⟨F.irreducible_polyQ hn⟩
  have hd := F.hd
  let pb := Algebra.adjoin.powerBasis' (F.isIntegral_alphaGen n)
  refine (NumberFieldOrder.discr_eq_discr (F.orderAlpha hn) pb.basis).symm.trans ?_
  let θ : IntegralPrimitiveElement (F.FieldK n) :=
    ⟨⟨F.alphaGen n, F.isIntegral_alphaGen n⟩, F.adjoin_alphaGen_eq_top n⟩
  have hpolyQ_monic : (F.polyQ n).Monic :=
    (thueSplitUnivar_monic (by omega) F.G n).map (Int.castRingHom ℚ)
  have hminZ : minpoly ℤ (F.alphaGen n) = thueSplitUnivar d F.G n := by
    apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (F.isIntegral_alphaGen n)]
    change minpoly ℚ (AdjoinRoot.root (F.polyQ n)) = F.polyQ n
    have hroot := AdjoinRoot.minpoly_root hpolyQ_monic.ne_zero
    rw [hpolyQ_monic.leadingCoeff, inv_one, map_one, mul_one] at hroot
    exact hroot
  have hminpoly : minpoly ℤ θ.1 = thueSplitUnivar d F.G n :=
    (minpoly.algHom_eq (IsScalarTower.toAlgHom ℤ (𝓞 (F.FieldK n)) (F.FieldK n))
      Subtype.val_injective θ.1).symm.trans hminZ
  have : IsLocalization (Algebra.algebraMapSubmonoid
      (Algebra.adjoin ℤ ({F.alphaGen n} : Set (F.FieldK n))) (nonZeroDivisors ℤ))
      (F.FieldK n) :=
    { map_units := fun ⟨_, D, hD, rfl⟩ ↦ by
        have hu : (D : F.FieldK n) ≠ 0 :=
          Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hD)
        exact IsUnit.mk0 _ hu
      surj := fun z ↦ by
        induction z using AdjoinRoot.induction_on with
        | ih p =>
          let D : ℤ := ∏ k ∈ Finset.range (p.natDegree + 1), ((p.coeff k).den : ℤ)
          have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦
            Int.natCast_ne_zero.mpr (p.coeff k).den_nz
          have hmem : (D : F.FieldK n) * AdjoinRoot.mk (F.polyQ n) p ∈
              Algebra.adjoin ℤ ({F.alphaGen n} : Set (F.FieldK n)) := by
            rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
              Finset.mul_sum]
            refine Subalgebra.sum_mem _ fun k hk ↦ ?_
            have hk_le : k ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have hdvd : ((p.coeff k).den : ℤ) ∣ D :=
              Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le))
            rcases hdvd with ⟨q, hq⟩
            have hcoeff_eq : (D : F.FieldK n) * algebraMap ℚ (F.FieldK n) (p.coeff k) =
                ((q * (p.coeff k).num : ℤ) : F.FieldK n) := by
              have hrat : (D : ℚ) * p.coeff k = ((q * (p.coeff k).num : ℤ) : ℚ) := by
                have hden : ((p.coeff k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (p.coeff k).den_nz
                rw [hq, Int.cast_mul, Int.cast_natCast, Int.cast_mul, ← Rat.mul_den_eq_num]
                ring
              calc (D : F.FieldK n) * algebraMap ℚ (F.FieldK n) (p.coeff k)
                  = algebraMap ℚ (F.FieldK n) ((D : ℚ) * p.coeff k) := by
                      rw [map_mul, map_intCast]
                _ = algebraMap ℚ (F.FieldK n) ((q * (p.coeff k).num : ℤ) : ℚ) := by rw [hrat]
                _ = ((q * (p.coeff k).num : ℤ) : F.FieldK n) := by rw [map_intCast]
            rw [← mul_assoc]
            change ((D : F.FieldK n) * algebraMap ℚ (F.FieldK n) (p.coeff k)) *
              (F.alphaGen n) ^ k ∈ Algebra.adjoin ℤ ({F.alphaGen n} : Set (F.FieldK n))
            rw [hcoeff_eq]
            exact Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _)
              (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) k)
          refine ⟨(⟨_, hmem⟩, ⟨(D : Algebra.adjoin ℤ ({F.alphaGen n} : Set (F.FieldK n))),
            D, mem_nonZeroDivisors_iff_ne_zero.mpr hD_ne, rfl⟩), ?_⟩
          simp [mul_comm]
      exists_of_eq := fun {a b} h ↦ by
        refine ⟨1, ?_⟩
        ext
        simpa using h }
  let bℚ : Module.Basis (Fin pb.dim) ℚ (F.FieldK n) :=
    pb.basis.localizationLocalization ℚ (nonZeroDivisors ℤ) (F.FieldK n)
  have hdim : θ.powerBasis.dim = pb.dim := by
    rw [← θ.powerBasis.finrank, ← pb.finrank]
    have h1 : Module.finrank ℚ (F.FieldK n) = d := (F.finrank_and_isTotallyReal_fieldK hn).1
    have h2 : Module.finrank ℤ (Algebra.adjoin ℤ ({F.alphaGen n} : Set (F.FieldK n))) = d := by
      have hp := (Algebra.adjoin.powerBasis' (F.isIntegral_alphaGen n)).finrank
      have hdeg : (minpoly ℤ (F.alphaGen n)).natDegree = d := by
        rw [hminZ, natDegree_thueSplitUnivar]
      rw [hp, Algebra.adjoin.powerBasis'_dim, hdeg]
    omega
  have hpow : Algebra.discr ℚ θ.powerBasis.basis = Algebra.discr ℚ bℚ := by
    rw [← Algebra.discr_reindex ℚ θ.powerBasis.basis (finCongr hdim)]
    congr 1
    funext i
    simp only [bℚ, Function.comp_apply, PowerBasis.basis_eq_pow, θ.powerBasis_gen,
      Module.Basis.localizationLocalization_apply]
    simp [pb, Algebra.adjoin.powerBasis'_gen]
    rfl
  have hloc := Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) (F.FieldK n)
    (Rₘ := ℚ) pb.basis
  apply Int.cast_injective (α := ℚ)
  change algebraMap ℤ ℚ (Algebra.discr ℤ pb.basis) =
    algebraMap ℤ ℚ (thueSplitUnivar d F.G n).discr
  rw [← hloc]
  change Algebra.discr ℚ bℚ = algebraMap ℤ ℚ (thueSplitUnivar d F.G n).discr
  rw [← hpow, θ.discr_powerBasis_eq_minpoly_discr, hminpoly]

/-- **Corollary 8 (`cor:regulatorbound`)**: the regulator of $\mathcal{O}_n = \mathbb{Z}[\alpha]$
satisfies $R_{\mathcal{O}_n} = \Omega(n)$. -/
theorem cor_regulatorbound :
    ∃ c > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ (hn : F.rootThreshold ≤ n),
        have : Fact (Irreducible (F.polyQ n)) := ⟨F.irreducible_polyQ hn⟩
        c * (n : ℝ) ≤ orderRegulator (F.orderAlpha hn) := by
  have hd := F.hd
  obtain ⟨c₇, hc₇, hc₇_bound⟩ := pohst_heuberger_order_regulator_bound d hd
  let iPen : Fin d := ⟨d - 2, by omega⟩
  let iLast : Fin d := ⟨d - 1, by omega⟩
  have hne_pair : iPen ≠ iLast := by
    intro h; have := congrArg Fin.val h; dsimp [iPen, iLast] at this; omega
  have hset_pair : ({iPen.1, iLast.1} : Set ℕ) = {d - 2, d - 1} := rfl
  obtain ⟨cPair, hcPair, nPair, hnPair⟩ := F.cor_rootbounds_sub hne_pair
  rw [ite_eq_left hset_pair] at hnPair
  have hδ_pos : 0 < |F.δLast| := F.abs_δLast_pos
  have htop_gt1 : 1 < F.topRoot := F.one_le_anteRoot_and_one_lt_topRoot.2
  have hlog_prod_pos : 0 < Real.log F.topRoot + Real.log |F.δLast| := by
    rw [← Real.log_mul (zero_lt_one.trans htop_gt1).ne' hδ_pos.ne']
    exact Real.log_pos F.one_lt_topRoot_mul_abs_δLast
  let iZero : Fin d := ⟨0, by omega⟩
  have hiZero_ne_last : iZero ≠ iLast := by
    intro h; have := congrArg Fin.val h; dsimp [iZero, iLast] at this; omega
  have hnot_pair0 : ({iZero.1, iLast.1} : Set ℕ) ≠ {d - 2, d - 1} := by
    intro h
    have hm : iZero.1 ∈ ({d - 2, d - 1} : Set ℕ) := h ▸ Set.mem_insert iZero.1 _
    simp [iZero] at hm; omega
  obtain ⟨cTop, hcTop, nTop, hnTop⟩ := F.cor_rootbounds_sub hiZero_ne_last
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_pair0] at hnTop
  have hmax_top : max (F.γ iZero) (F.γ iLast) = F.topRoot :=
    max_eq_right (F.γ_monotone (Fin.mk_le_mk.mpr (by omega)))
  rw [hmax_top] at hnTop
  have hlog_gap_pos : 0 < 2 * (Real.log F.topRoot + Real.log |F.δLast|) := by linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt
    ((2 * |Real.log cPair| + 2 * |Real.log cTop| + 2 * d * d * Real.log 2) /
      (Real.log F.topRoot + Real.log |F.δLast|) + 1)
  refine ⟨c₇ * (Real.log F.topRoot + Real.log |F.δLast|), mul_pos hc₇ hlog_prod_pos,
    max (max F.rootThreshold (max nPair nTop)) (max N₀ 1), fun n hn hn_rt ↦ ?_⟩
  have : Fact (Irreducible (F.polyQ n)) := ⟨F.irreducible_polyQ hn_rt⟩
  have hn_nPair : nPair ≤ n := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_of_max_le_left hn))
  have hn_nTop : nTop ≤ n := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_of_max_le_left hn))
  have hn_N₀ : N₀ ≤ n := le_trans (le_max_left _ _) (le_of_max_le_right hn)
  have hfinK : Module.finrank ℚ (F.FieldK n) = d :=
    (F.finrank_and_isTotallyReal_fieldK hn_rt).1
  have htotK : NumberField.IsTotallyReal (F.FieldK n) :=
    (F.finrank_and_isTotallyReal_fieldK hn_rt).2
  have h7 := hc₇_bound (F.FieldK n) hfinK (F.orderAlpha hn_rt)
  rw [F.discr_orderAlpha hn_rt] at h7
  -- Evaluate `((thueSplitUnivar d F.G n).discr : ℝ)` as product of squared root differences
  have hdiscr_prod : (((thueSplitUnivar d F.G n).discr : ℤ) : ℝ) =
      ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, (F.approxRoot n i - F.approxRoot n j) ^ 2 := by
    have hmonic : (thueSplitUnivar d F.G n).Monic := thueSplitUnivar_monic (by omega) F.G n
    have hmap_discr : (((thueSplitUnivar d F.G n).discr : ℤ) : ℝ) =
        ((thueSplitUnivar d F.G n).map (Int.castRingHom ℝ)).discr := by
      simpa using (hmonic.discr_map (Int.castRingHom ℝ)).symm
    have hprod := F.thueSplitUnivar_map_eq_prod (RingHom.id ℝ) hn_rt
    simp only [RingHom.id_comp] at hprod
    rw [hmap_discr, hprod]
    simpa using Polynomial.discr_prod_X_sub_C (fun i : Fin d ↦ F.approxRoot n i)
  have hpair_ge : ∀ i : Fin d, ∀ j ∈ Finset.Ioi i,
      (1 / 4 : ℝ) ≤ (F.approxRoot n i - F.approxRoot n j) ^ 2 := by
    intro i j hj
    have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
    have hG_ne : F.G i n ≠ F.G j n := fun h ↦ hij ((F.rootThreshold_spec hn_rt).1 h)
    have hG1 : (1 : ℝ) ≤ |(F.G i n : ℝ) - (F.G j n : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hG_ne)
    have h1 := (F.half_abs_G_sub_le_abs_approxRoot_sub hn_rt hij).1
    have habs : (1 / 2 : ℝ) ≤ |F.approxRoot n i - F.approxRoot n j| := by linarith
    calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
      _ ≤ |F.approxRoot n i - F.approxRoot n j| ^ 2 := by gcongr
      _ = (F.approxRoot n i - F.approxRoot n j) ^ 2 := sq_abs _
  have hrow_ge : ∀ i : Fin d,
      (1 / 4 : ℝ) ^ (Finset.Ioi i).card ≤
        ∏ j ∈ Finset.Ioi i, (F.approxRoot n i - F.approxRoot n j) ^ 2 := by
    intro i
    calc (1 / 4 : ℝ) ^ (Finset.Ioi i).card
        = ∏ _j ∈ Finset.Ioi i, (1 / 4 : ℝ) := by simp
      _ ≤ ∏ j ∈ Finset.Ioi i, (F.approxRoot n i - F.approxRoot n j) ^ 2 :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun j hj ↦ hpair_ge i j hj
  have hpen_row :
      (cPair ^ 2 * |F.δLast| ^ (2 * n)) * (1 / 4 : ℝ) ^ ((Finset.Ioi iPen).erase iLast).card ≤
        ∏ j ∈ Finset.Ioi iPen, (F.approxRoot n iPen - F.approxRoot n j) ^ 2 := by
    have hmem : iLast ∈ Finset.Ioi iPen := by
      rw [Finset.mem_Ioi, Fin.lt_def]
      dsimp [iPen, iLast]
      omega
    rw [← Finset.mul_prod_erase _ _ hmem]
    have hbig : cPair ^ 2 * |F.δLast| ^ (2 * n) ≤
        (F.approxRoot n iPen - F.approxRoot n iLast) ^ 2 := by
      have h1 := hnPair n hn_nPair
      dsimp only at h1
      calc cPair ^ 2 * |F.δLast| ^ (2 * n)
          = (cPair * |F.δLast| ^ n) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm n 2]
        _ ≤ |F.approxRoot n iPen - F.approxRoot n iLast| ^ 2 := by gcongr
        _ = (F.approxRoot n iPen - F.approxRoot n iLast) ^ 2 := sq_abs _
    have hrest : (1 / 4 : ℝ) ^ ((Finset.Ioi iPen).erase iLast).card ≤
        ∏ j ∈ (Finset.Ioi iPen).erase iLast, (F.approxRoot n iPen - F.approxRoot n j) ^ 2 := by
      calc (1 / 4 : ℝ) ^ ((Finset.Ioi iPen).erase iLast).card
          = ∏ _j ∈ (Finset.Ioi iPen).erase iLast, (1 / 4 : ℝ) := by simp
        _ ≤ ∏ j ∈ (Finset.Ioi iPen).erase iLast, (F.approxRoot n iPen - F.approxRoot n j) ^ 2 :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun j hj ↦
              hpair_ge iPen j (Finset.mem_of_mem_erase hj)
    exact mul_le_mul hbig hrest (by positivity) (by positivity)
  have hzero_row :
      (cTop ^ 2 * F.topRoot ^ (2 * n)) * (1 / 4 : ℝ) ^ ((Finset.Ioi iZero).erase iLast).card ≤
        ∏ j ∈ Finset.Ioi iZero, (F.approxRoot n iZero - F.approxRoot n j) ^ 2 := by
    have hmem : iLast ∈ Finset.Ioi iZero := by
      rw [Finset.mem_Ioi, Fin.lt_def]
      dsimp [iZero, iLast]
      omega
    rw [← Finset.mul_prod_erase _ _ hmem]
    have hbig : cTop ^ 2 * F.topRoot ^ (2 * n) ≤
        (F.approxRoot n iZero - F.approxRoot n iLast) ^ 2 := by
      have h1 := hnTop n hn_nTop
      dsimp only at h1
      calc cTop ^ 2 * F.topRoot ^ (2 * n)
          = (cTop * F.topRoot ^ n) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm n 2]
        _ ≤ |F.approxRoot n iZero - F.approxRoot n iLast| ^ 2 := by gcongr
        _ = (F.approxRoot n iZero - F.approxRoot n iLast) ^ 2 := sq_abs _
    have hrest : (1 / 4 : ℝ) ^ ((Finset.Ioi iZero).erase iLast).card ≤
        ∏ j ∈ (Finset.Ioi iZero).erase iLast, (F.approxRoot n iZero - F.approxRoot n j) ^ 2 := by
      calc (1 / 4 : ℝ) ^ ((Finset.Ioi iZero).erase iLast).card
          = ∏ _j ∈ (Finset.Ioi iZero).erase iLast, (1 / 4 : ℝ) := by simp
        _ ≤ ∏ j ∈ (Finset.Ioi iZero).erase iLast, (F.approxRoot n iZero - F.approxRoot n j) ^ 2 :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num) fun j hj ↦
              hpair_ge iZero j (Finset.mem_of_mem_erase hj)
    exact mul_le_mul hbig hrest (by positivity) (by positivity)
  have hiZero_ne_iPen : iZero ≠ iPen := by
    intro h; have := congrArg Fin.val h; dsimp [iZero, iPen] at this; omega
  have hiPen_mem_erase : iPen ∈ Finset.univ.erase iZero :=
    Finset.mem_erase.mpr ⟨hiZero_ne_iPen.symm, Finset.mem_univ _⟩
  have hdiscr_ge :
      cTop ^ 2 * cPair ^ 2 * (1 / 4 : ℝ) ^ (d * d) * (F.topRoot ^ (2 * n) * |F.δLast| ^ (2 * n)) ≤
        (((thueSplitUnivar d F.G n).discr : ℤ) : ℝ) := by
    rw [hdiscr_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ iZero),
      ← Finset.mul_prod_erase (Finset.univ.erase iZero) _ hiPen_mem_erase]
    have hother_rows :
        (1 / 4 : ℝ) ^ (∑ i ∈ (Finset.univ.erase iZero).erase iPen, (Finset.Ioi i).card) ≤
        ∏ i ∈ (Finset.univ.erase iZero).erase iPen,
          ∏ j ∈ Finset.Ioi i, (F.approxRoot n i - F.approxRoot n j) ^ 2 := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ hrow_ge i
    have hcard_sum : ((Finset.Ioi iZero).erase iLast).card +
        ((Finset.Ioi iPen).erase iLast).card +
        ∑ i ∈ (Finset.univ.erase iZero).erase iPen, (Finset.Ioi i).card ≤ d * d := by
      have h1 : ((Finset.Ioi iZero).erase iLast).card ≤ d :=
        (Finset.card_le_univ _).trans (by simp)
      have h2 : ((Finset.Ioi iPen).erase iLast).card ≤ d :=
        (Finset.card_le_univ _).trans (by simp)
      have h3 : ∑ i ∈ (Finset.univ.erase iZero).erase iPen, (Finset.Ioi i).card ≤
          ∑ _i ∈ (Finset.univ.erase iZero).erase iPen, d :=
        Finset.sum_le_sum fun i _ ↦ (Finset.card_le_univ _).trans (by simp)
      have hcard_er : ((Finset.univ.erase iZero).erase iPen).card = d - 2 := by
        rw [Finset.card_erase_of_mem hiPen_mem_erase, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_fin]
        omega
      have h4 : ∑ _i ∈ (Finset.univ.erase iZero).erase iPen, d = (d - 2) * d := by
        rw [Finset.sum_const, hcard_er, smul_eq_mul]
      have h5 : d + d + (d - 2) * d = d * d := by
        calc d + d + (d - 2) * d = (2 + (d - 2)) * d := by ring
          _ = d * d := by congr 1; omega
      omega
    have hpow_le : (1 / 4 : ℝ) ^ (d * d) ≤
        (1 / 4 : ℝ) ^ (((Finset.Ioi iZero).erase iLast).card +
          ((Finset.Ioi iPen).erase iLast).card +
          ∑ i ∈ (Finset.univ.erase iZero).erase iPen, (Finset.Ioi i).card) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard_sum
    calc cTop ^ 2 * cPair ^ 2 * (1 / 4 : ℝ) ^ (d * d) *
          (F.topRoot ^ (2 * n) * |F.δLast| ^ (2 * n))
        ≤ cTop ^ 2 * cPair ^ 2 *
            (1 / 4 : ℝ) ^ (((Finset.Ioi iZero).erase iLast).card +
              ((Finset.Ioi iPen).erase iLast).card +
              ∑ i ∈ (Finset.univ.erase iZero).erase iPen, (Finset.Ioi i).card) *
            (F.topRoot ^ (2 * n) * |F.δLast| ^ (2 * n)) := by gcongr
      _ = ((cTop ^ 2 * F.topRoot ^ (2 * n)) *
            (1 / 4 : ℝ) ^ ((Finset.Ioi iZero).erase iLast).card) *
            (((cPair ^ 2 * |F.δLast| ^ (2 * n)) *
              (1 / 4 : ℝ) ^ ((Finset.Ioi iPen).erase iLast).card) *
              (1 / 4 : ℝ) ^ (∑ i ∈ (Finset.univ.erase iZero).erase iPen,
                (Finset.Ioi i).card)) := by
          rw [pow_add, pow_add]; ring
      _ ≤ (∏ j ∈ Finset.Ioi iZero, (F.approxRoot n iZero - F.approxRoot n j) ^ 2) *
            ((∏ j ∈ Finset.Ioi iPen, (F.approxRoot n iPen - F.approxRoot n j) ^ 2) *
              ∏ i ∈ (Finset.univ.erase iZero).erase iPen,
                ∏ j ∈ Finset.Ioi i, (F.approxRoot n i - F.approxRoot n j) ^ 2) :=
          mul_le_mul hzero_row (mul_le_mul hpen_row hother_rows (by positivity) (by positivity))
            (by positivity) (by positivity)
  have hdiscr_pos : 0 < (((thueSplitUnivar d F.G n).discr : ℤ) : ℝ) :=
    lt_of_lt_of_le (by positivity) hdiscr_ge
  have habs_discr : |(((thueSplitUnivar d F.G n).discr : ℤ) : ℝ)| =
      (((thueSplitUnivar d F.G n).discr : ℤ) : ℝ) := abs_of_pos hdiscr_pos
  have hlog_discr : (n : ℝ) * (Real.log F.topRoot + Real.log |F.δLast|) ≤
      Real.log |(((thueSplitUnivar d F.G n).discr : ℤ) : ℝ)| := by
    rw [habs_discr]
    have h1 := Real.log_le_log (by positivity) hdiscr_ge
    have hpow4 : (1 / 4 : ℝ) ^ (d * d) = ((2 : ℝ) ^ (2 * (d * d)))⁻¹ := by
      rw [one_div, inv_pow, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul,
        mul_comm 2 (d * d)]
    rw [hpow4] at h1
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_inv, Real.log_pow,
      Real.log_pow, Real.log_pow] at h1
    have hN₀_real : (2 * |Real.log cPair| + 2 * |Real.log cTop| +
        2 * (d : ℝ) * (d : ℝ) * Real.log 2) /
        (Real.log F.topRoot + Real.log |F.δLast|) < (n : ℝ) := by
      have : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_N₀
      linarith
    have hmul_gt : 2 * |Real.log cPair| + 2 * |Real.log cTop| +
        2 * (d : ℝ) * (d : ℝ) * Real.log 2 <
        (n : ℝ) * (Real.log F.topRoot + Real.log |F.δLast|) := by
      have hstep := (div_lt_iff₀ hlog_prod_pos).mp hN₀_real
      linarith [mul_comm (n : ℝ) (Real.log F.topRoot + Real.log |F.δLast|)]
    have hlogc_ge : -|Real.log cPair| ≤ Real.log cPair := neg_abs_le _
    have hlogtop_ge : -|Real.log cTop| ≤ Real.log cTop := neg_abs_le _
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    push_cast at h1
    nlinarith
  calc c₇ * (Real.log F.topRoot + Real.log |F.δLast|) * (n : ℝ)
      = c₇ * ((n : ℝ) * (Real.log F.topRoot + Real.log |F.δLast|)) := by ring
    _ ≤ c₇ * Real.log |(((thueSplitUnivar d F.G n).discr : ℤ) : ℝ)| :=
        mul_le_mul_of_nonneg_left hlog_discr hc₇.le
    _ ≤ orderRegulator (F.orderAlpha hn_rt) := h7

/-- The unit
$\eta_j^{(0)}(n) = \alpha^{(0)} - G_j(n) \in \mathcal{O}_n^\times \le (\mathcal{O}_{K_n})^\times$.
-/
noncomputable def etaUnit {n : ℕ} (hn : F.rootThreshold ≤ n) (j : Fin d) :
    have : Fact (Irreducible (F.polyQ n)) := ⟨F.irreducible_polyQ hn⟩
    (𝓞 (F.FieldK n))ˣ := by
  have : Fact (Irreducible (F.polyQ n)) := ⟨F.irreducible_polyQ hn⟩
  let uVal : F.FieldK n := F.alphaGen n - (F.G j n : F.FieldK n)
  let vVal : F.FieldK n := ∏ k ∈ Finset.univ.erase j, (F.alphaGen n - (F.G k n : F.FieldK n))
  have huv : uVal * vVal = 1 := by
    have hmul : uVal * vVal = ∏ k : Fin d, (F.alphaGen n - (F.G k n : F.FieldK n)) :=
      Finset.mul_prod_erase Finset.univ (fun k ↦ F.alphaGen n - (F.G k n : F.FieldK n))
        (Finset.mem_univ j)
    have hmap : (AdjoinRoot.of (F.polyQ n)).comp (Int.castRingHom ℚ) =
        algebraMap ℤ (F.FieldK n) := Subsingleton.elim _ _
    have hev := AdjoinRoot.eval₂_root (F.polyQ n)
    conv_lhs at hev =>
      arg 3
      change ((∏ i : Fin d, (X - C (F.G i n))) - 1).map (Int.castRingHom ℚ)
    rw [Polynomial.eval₂_map] at hev
    have hev' := (congrArg (fun f ↦ Polynomial.eval₂ f (AdjoinRoot.root (F.polyQ n))
      ((∏ i : Fin d, (X - C (F.G i n))) - 1)) hmap).symm.trans hev
    have heval_prod : ∀ s : Finset (Fin d),
        Polynomial.eval₂ (algebraMap ℤ (F.FieldK n)) (F.alphaGen n)
          (∏ i ∈ s, (X - C (F.G i n))) =
        ∏ i ∈ s, (F.alphaGen n - (F.G i n : F.FieldK n)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Polynomial.eval₂_mul, ih, Finset.prod_insert ha,
          Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
        rfl
    change Polynomial.eval₂ (algebraMap ℤ (F.FieldK n)) (F.alphaGen n)
      ((∏ i : Fin d, (X - C (F.G i n))) - 1) = 0 at hev'
    rw [Polynomial.eval₂_sub, heval_prod, Polynomial.eval₂_one] at hev'
    rw [hmul]
    exact sub_eq_zero.mp hev'
  have hu_int : IsIntegral ℤ uVal :=
    (F.isIntegral_alphaGen n).sub (isIntegral_intCast (F.G j n))
  have hv_int : IsIntegral ℤ vVal :=
    IsIntegral.prod _ fun k _ ↦ (F.isIntegral_alphaGen n).sub (isIntegral_intCast (F.G k n))
  exact
    { val := ⟨uVal, hu_int⟩
      inv := ⟨vVal, hv_int⟩
      val_inv := Subtype.ext huv
      inv_val := by
        ext
        change vVal * uVal = 1
        rw [mul_comm]
        exact huv }

/-- Every unit $\eta_j^{(0)}(n)$ lies in `orderUnitsSubgroup (F.orderAlpha hn)`. -/
theorem etaUnit_mem_orderUnitsSubgroup {n : ℕ} (hn : F.rootThreshold ≤ n) (j : Fin d) :
    (have : Fact (Irreducible (F.polyQ n)) := ⟨F.irreducible_polyQ hn⟩
    F.etaUnit hn j ∈ orderUnitsSubgroup (F.orderAlpha hn)) := by
  have : Fact (Irreducible (F.polyQ n)) := ⟨F.irreducible_polyQ hn⟩
  have hmem : ∀ k : Fin d, F.alphaGen n - (F.G k n : F.FieldK n) ∈
      (F.orderAlpha hn).toSubalgebra := by
    intro k
    exact Subalgebra.sub_mem _ (Algebra.subset_adjoin (Set.mem_singleton _))
      (Subalgebra.intCast_mem _ (F.G k n))
  refine ⟨?_, ?_⟩
  · rw [NumberFieldOrder.mem_toRingOfIntegers]
    change F.alphaGen n - (F.G j n : F.FieldK n) ∈ (F.orderAlpha hn).toSubalgebra
    exact hmem j
  · rw [NumberFieldOrder.mem_toRingOfIntegers]
    change ∏ k ∈ Finset.univ.erase j, (F.alphaGen n - (F.G k n : F.FieldK n)) ∈
      (F.orderAlpha hn).toSubalgebra
    exact Subalgebra.prod_mem _ fun k _ ↦ hmem k

/-- Bijection between `Fin d` and the $d$ real infinite places of $K_n$ sending $i$ to the place
induced by `F.realEmbeddingK hn i`. -/
@[expose] noncomputable def equivPlaceK {n : ℕ} (hn : F.rootThreshold ≤ n) :
    have : Fact (Irreducible (F.polyQ n)) := ⟨F.irreducible_polyQ hn⟩
    Fin d ≃ InfinitePlace (F.FieldK n) := by
  have : Fact (Irreducible (F.polyQ n)) := ⟨F.irreducible_polyQ hn⟩
  have hfinK : Module.finrank ℚ (F.FieldK n) = d :=
    (F.finrank_and_isTotallyReal_fieldK hn).1
  have htotK : NumberField.IsTotallyReal (F.FieldK n) :=
    (F.finrank_and_isTotallyReal_fieldK hn).2
  let f : Fin d → InfinitePlace (F.FieldK n) := fun i ↦
    InfinitePlace.mk (Complex.ofRealHom.comp (F.realEmbeddingK hn i))
  have hinj : Function.Injective f := by
    intro i j hij
    rcases InfinitePlace.mk_eq_iff.mp hij with h | h
    · have hroot := RingHom.congr_fun h (F.alphaGen n)
      simp only [RingHom.comp_apply, Complex.ofRealHom_eq_coe, alphaGen,
        F.realEmbeddingK_root hn] at hroot
      exact F.injective_approxRoot hn (Complex.ofReal_injective hroot)
    · have hroot := RingHom.congr_fun h (F.alphaGen n)
      simp only [RingHom.comp_apply, Complex.ofRealHom_eq_coe,
        NumberField.ComplexEmbedding.conjugate_coe_eq,
        Complex.conj_ofReal, alphaGen, F.realEmbeddingK_root hn] at hroot
      exact F.injective_approxRoot hn (Complex.ofReal_injective hroot)
  have hcard : Fintype.card (Fin d) = Fintype.card (InfinitePlace (F.FieldK n)) := by
    rw [Fintype.card_fin, card_infinitePlace_of_isTotallyReal (F.FieldK n), hfinK]
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩)

@[simp]
theorem equivPlaceK_apply_etaUnit {n : ℕ} (hn : F.rootThreshold ≤ n) (i j : Fin d) :
    have : Fact (Irreducible (F.polyQ n)) := ⟨F.irreducible_polyQ hn⟩
    (F.equivPlaceK hn i) ((F.etaUnit hn j : (𝓞 (F.FieldK n))ˣ) : F.FieldK n) =
      |F.eta n i j| := by
  have : Fact (Irreducible (F.polyQ n)) := ⟨F.irreducible_polyQ hn⟩
  have hplace : F.equivPlaceK hn i =
      InfinitePlace.mk (Complex.ofRealHom.comp (F.realEmbeddingK hn i)) := rfl
  rw [hplace, InfinitePlace.apply]
  change ‖(Complex.ofRealHom.comp (F.realEmbeddingK hn i))
    (F.alphaGen n - (F.G j n : F.FieldK n))‖ = |F.approxRoot n i - (F.G j n : ℝ)|
  simp only [RingHom.comp_apply, Complex.ofRealHom_eq_coe, map_sub, map_intCast,
    alphaGen, F.realEmbeddingK_root hn, ← Complex.ofReal_intCast, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]

/-- **Lemma 9 (`lem:regNindex`)**: for the subgroup
$G_n = \langle -1, \eta_0^{(0)}, \dots, \eta_{d-2}^{(0)} \rangle \le \mathcal{O}_n^\times$,
its regulator satisfies $R_{G_n} = \Theta(n^{d-1})$ and its index
$I_n = [\mathcal{O}_n^\times : G_n]$ satisfies $I_n = O(n^{d-2})$. -/
theorem lem_regNindex :
    ∃ (cR₁ cR₂ cI : ℝ) (n₀ : ℕ), 0 < cR₁ ∧ 0 < cR₂ ∧ 0 < cI ∧
      ∀ n ≥ n₀, ∀ (hn : F.rootThreshold ≤ n),
        have : Fact (Irreducible (F.polyQ n)) := ⟨F.irreducible_polyQ hn⟩
        have hr : rank (F.FieldK n) = d - 1 := by
          have hfin := (F.finrank_and_isTotallyReal_fieldK hn).1
          have htot := (F.finrank_and_isTotallyReal_fieldK hn).2
          unfold rank
          rw [card_infinitePlace_of_isTotallyReal (F.FieldK n), hfin]
        let u : Fin (rank (F.FieldK n)) → (𝓞 (F.FieldK n))ˣ := fun j ↦
          F.etaUnit hn ⟨j.1, by omega⟩
        let idx : ℕ := (Subgroup.closure (Set.range u) ⊔ torsion (F.FieldK n)).relIndex
          (orderUnitsSubgroup (F.orderAlpha hn) ⊔ torsion (F.FieldK n))
        cR₁ * (n : ℝ) ^ (d - 1) ≤ regOfFamily u ∧
        regOfFamily u ≤ cR₂ * (n : ℝ) ^ (d - 1) ∧
        (idx : ℝ) ≤ cI * (n : ℝ) ^ (d - 2) := by
  classical
  have hd := F.hd
  obtain ⟨⟨cR₂, hcR₂, nR₂, hnR₂⟩, ⟨cR₁, hcR₁, nR₁, hnR₁⟩⟩ :=
    F.lem_etamatrixdet (by omega : 1 ≤ d - 1) le_rfl
  obtain ⟨cO, hcO, nO, hnO⟩ := F.cor_regulatorbound
  refine ⟨cR₁, cR₂, cR₂ / cO, max (max F.rootThreshold nR₁) (max (max nR₂ nO) 1),
    hcR₁, hcR₂, div_pos hcR₂ hcO, fun n hn hn_rt ↦ ?_⟩
  have : Fact (Irreducible (F.polyQ n)) := ⟨F.irreducible_polyQ hn_rt⟩
  have hfinK := (F.finrank_and_isTotallyReal_fieldK hn_rt).1
  have htotK := (F.finrank_and_isTotallyReal_fieldK hn_rt).2
  have hr : rank (F.FieldK n) = d - 1 := by
    unfold rank
    rw [card_infinitePlace_of_isTotallyReal (F.FieldK n), hfinK]
  have hn_nR₁ : nR₁ ≤ n := le_trans (le_max_right _ _) (le_of_max_le_left hn)
  have hn_nR₂ : nR₂ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_of_max_le_right hn))
  have hn_nO : nO ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_of_max_le_right hn))
  have hn_1 : 1 ≤ n := le_trans (le_max_right _ _) (le_of_max_le_right hn)
  let u : Fin (rank (F.FieldK n)) → (𝓞 (F.FieldK n))ˣ := fun j ↦
    F.etaUnit hn_rt ⟨j.1, by omega⟩
  -- Identify `regOfFamily u` with `|(F.etaLogSubmatrix n (d - 1) (by omega)).det|`
  let wLast : InfinitePlace (F.FieldK n) := F.equivPlaceK hn_rt ⟨d - 1, by omega⟩
  let eSub : {w : InfinitePlace (F.FieldK n) // w ≠ wLast} ≃ Fin (rank (F.FieldK n)) :=
    { toFun := fun w ↦ ⟨((F.equivPlaceK hn_rt).symm w.1).1, by
        have hne : (F.equivPlaceK hn_rt).symm w.1 ≠ ⟨d - 1, by omega⟩ := by
          intro h; apply w.2
          have := congrArg (F.equivPlaceK hn_rt) h
          simpa [wLast] using this
        have hlt := ((F.equivPlaceK hn_rt).symm w.1).2
        have hv : ((F.equivPlaceK hn_rt).symm w.1).1 ≠ d - 1 := Fin.val_ne_of_ne hne
        omega⟩
      invFun := fun i ↦ ⟨F.equivPlaceK hn_rt ⟨i.1, by omega⟩, by
        intro h
        have hinj := (F.equivPlaceK hn_rt).injective h
        have hv := congrArg Fin.val hinj
        dsimp at hv
        omega⟩
      left_inv := fun w ↦ by
        ext
        simp
      right_inv := fun i ↦ by
        ext
        simp }
  have hreg_eq : regOfFamily u = |(F.etaLogSubmatrix n (d - 1) (by omega)).det| := by
    rw [regOfFamily_eq_det u wLast eSub]
    let eFin : {w : InfinitePlace (F.FieldK n) // w ≠ wLast} ≃ Fin (d - 1) :=
      eSub.trans (finCongr hr)
    rw [← Matrix.det_reindex_self eFin, ← Matrix.det_transpose]
    congr 2
    ext i j
    simp only [Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.of_apply]
    have hw_eq : (eFin.symm i).1 = F.equivPlaceK hn_rt ⟨i.1, by omega⟩ := by
      dsimp [eFin, eSub]
    have hu_eq : u (eSub (eFin.symm j)) = F.etaUnit hn_rt ⟨j.1, by omega⟩ := by
      have hidx_eq : (⟨(eSub (eFin.symm j)).1, by omega⟩ : Fin d) = ⟨j.1, by omega⟩ := by
        ext
        simp [eFin, eSub.apply_symm_apply]
      exact congrArg (F.etaUnit hn_rt) hidx_eq
    rw [hw_eq, hu_eq, F.equivPlaceK_apply_etaUnit]
    simp [etaLogSubmatrix_def, IsTotallyReal.mult_eq]
  have hR_lo : cR₁ * (n : ℝ) ^ (d - 1) ≤ regOfFamily u := by
    rw [hreg_eq]
    have h1 := hnR₁ n hn_nR₁
    simpa using h1
  have hR_hi : regOfFamily u ≤ cR₂ * (n : ℝ) ^ (d - 1) := by
    rw [hreg_eq]
    have h1 := hnR₂ n hn_nR₂
    simpa using h1
  have hrel := regOfFamily_eq_relIndex_mul_orderRegulator (F.orderAlpha hn_rt)
    (fun j ↦ F.etaUnit_mem_orderUnitsSubgroup hn_rt ⟨j.1, by omega⟩)
  have hO_lo : cO * (n : ℝ) ≤ orderRegulator (F.orderAlpha hn_rt) := hnO n hn_nO hn_rt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  let idx : ℕ := (Subgroup.closure (Set.range u) ⊔ torsion (F.FieldK n)).relIndex
    (orderUnitsSubgroup (F.orderAlpha hn_rt) ⊔ torsion (F.FieldK n))
  have hI_hi : (idx : ℝ) ≤ (cR₂ / cO) * (n : ℝ) ^ (d - 2) := by
    have hmul_le : (idx : ℝ) * (cO * (n : ℝ)) ≤ cR₂ * (n : ℝ) ^ (d - 1) := by
      calc (idx : ℝ) * (cO * (n : ℝ))
          ≤ (idx : ℝ) * orderRegulator (F.orderAlpha hn_rt) :=
            mul_le_mul_of_nonneg_left hO_lo (Nat.cast_nonneg _)
        _ = regOfFamily u := hrel.symm
        _ ≤ cR₂ * (n : ℝ) ^ (d - 1) := hR_hi
    have hd_pow : (n : ℝ) ^ (d - 1) = (n : ℝ) ^ (d - 2) * (n : ℝ) := by
      rw [show d - 1 = (d - 2) + 1 by omega, pow_succ]
    rw [hd_pow] at hmul_le
    have hcancel : (idx : ℝ) * cO ≤ cR₂ * (n : ℝ) ^ (d - 2) := by
      have h1 : ((idx : ℝ) * cO) * (n : ℝ) ≤ (cR₂ * (n : ℝ) ^ (d - 2)) * (n : ℝ) := by
        linarith
      exact le_of_mul_le_mul_right h1 hn_pos
    rwa [div_mul_eq_mul_div, le_div_iff₀ hcO]
  exact ⟨hR_lo, hR_hi, hI_hi⟩

/-- **Lemma 9 (`lem:regNindex`, explicit subgroup index)**: since $K_n$ admits a real embedding,
its torsion unit subgroup is $\mu(K_n) = \langle -1 \rangle \le \mathcal{O}_n^\times$, so the
subgroup $G_n = \langle -1, \eta_0^{(0)}, \dots, \eta_{d-2}^{(0)} \rangle \le \mathcal{O}_n^\times$
satisfies $[\mathcal{O}_n^\times : G_n] \le c_I n^{d-2}$. -/
theorem lem_regNindex_subgroup :
    ∃ (cI : ℝ) (n₀ : ℕ), 0 < cI ∧
      ∀ n ≥ n₀, ∀ (hn : F.rootThreshold ≤ n),
        have : Fact (Irreducible (F.polyQ n)) := ⟨F.irreducible_polyQ hn⟩
        have hr : rank (F.FieldK n) = d - 1 := by
          have hfin := (F.finrank_and_isTotallyReal_fieldK hn).1
          have htot := (F.finrank_and_isTotallyReal_fieldK hn).2
          unfold rank
          rw [card_infinitePlace_of_isTotallyReal (F.FieldK n), hfin]
        let u : Fin (rank (F.FieldK n)) → (𝓞 (F.FieldK n))ˣ := fun j ↦
          F.etaUnit hn ⟨j.1, by omega⟩
        ((Subgroup.closure (insert (-1 : (𝓞 (F.FieldK n))ˣ) (Set.range u))).relIndex
          (orderUnitsSubgroup (F.orderAlpha hn)) : ℝ) ≤ cI * (n : ℝ) ^ (d - 2) := by
  obtain ⟨_, _, cI, n₀, _, _, hcI, hn₀⟩ := F.lem_regNindex
  refine ⟨cI, n₀, hcI, fun n hn hn_rt ↦ ?_⟩
  have : Fact (Irreducible (F.polyQ n)) := ⟨F.irreducible_polyQ hn_rt⟩
  have hd := F.hd
  have hfinK := (F.finrank_and_isTotallyReal_fieldK hn_rt).1
  have htotK := (F.finrank_and_isTotallyReal_fieldK hn_rt).2
  have hr : rank (F.FieldK n) = d - 1 := by
    unfold rank
    rw [card_infinitePlace_of_isTotallyReal (F.FieldK n), hfinK]
  let u : Fin (rank (F.FieldK n)) → (𝓞 (F.FieldK n))ˣ := fun j ↦
    F.etaUnit hn_rt ⟨j.1, by omega⟩
  have htorsion :
      torsion (F.FieldK n) = Subgroup.closure {(-1 : (𝓞 (F.FieldK n))ˣ)} := by
    refine le_antisymm ?_ ((Subgroup.closure_le _).mpr (Set.singleton_subset_iff.mpr
      neg_one_mem_torsion))
    intro x hx
    obtain ⟨m, hm, hxm⟩ := isOfFinOrder_iff_pow_eq_one.mp ((CommGroup.mem_torsion x).mp hx)
    let σ : F.FieldK n →+* ℝ := F.realEmbeddingK hn_rt ⟨0, by omega⟩
    let r : ℝ := σ ((x : 𝓞 (F.FieldK n)) : F.FieldK n)
    have hval : (((x : 𝓞 (F.FieldK n)) : F.FieldK n) ^ m) = 1 := by
      have h1 := congrArg
        (fun y : (𝓞 (F.FieldK n))ˣ ↦ ((y : 𝓞 (F.FieldK n)) : F.FieldK n)) hxm
      simpa using h1
    have hrm : r ^ m = 1 := by
      dsimp [r]
      rw [← map_pow, hval, map_one]
    have habs1 : |r| = 1 :=
      (pow_eq_one_iff_of_nonneg (abs_nonneg r) hm.ne').mp
        (by rw [← abs_pow, hrm, abs_one])
    rcases abs_eq zero_le_one |>.mp habs1 with hr1 | hr1
    · have hK : ((x : 𝓞 (F.FieldK n)) : F.FieldK n) = 1 :=
        σ.injective (by simpa [r] using hr1)
      have hx1 : x = 1 := Units.ext (Subtype.ext hK)
      rw [hx1]
      exact Subgroup.one_mem _
    · have hK : ((x : 𝓞 (F.FieldK n)) : F.FieldK n) = -1 :=
        σ.injective (by simpa [r] using hr1)
      have hxm1 : x = -1 := Units.ext (Subtype.ext hK)
      rw [hxm1]
      exact Subgroup.subset_closure (Set.mem_singleton _)
  have hneg1_mem : (-1 : (𝓞 (F.FieldK n))ˣ) ∈ orderUnitsSubgroup (F.orderAlpha hn_rt) :=
    ⟨by simp, by simp⟩
  have hG_eq :
      Subgroup.closure (Set.range u) ⊔ torsion (F.FieldK n) =
        Subgroup.closure (insert (-1 : (𝓞 (F.FieldK n))ˣ) (Set.range u)) := by
    rw [htorsion, ← Subgroup.closure_union, Set.union_singleton]
  have hO_eq :
      orderUnitsSubgroup (F.orderAlpha hn_rt) ⊔ torsion (F.FieldK n) =
        orderUnitsSubgroup (F.orderAlpha hn_rt) := by
    rw [htorsion]
    exact sup_eq_left.mpr ((Subgroup.closure_le _).mpr (Set.singleton_subset_iff.mpr hneg1_mem))
  obtain ⟨_, _, hidx⟩ := hn₀ n hn hn_rt
  rw [hG_eq, hO_eq] at hidx
  exact hidx

end SplitRecurrenceFamily

end Papers.arxiv_2406_01111
