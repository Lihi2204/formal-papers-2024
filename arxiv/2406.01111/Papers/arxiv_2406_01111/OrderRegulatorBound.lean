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

public import PaperLib.NumberTheory.MahlerMeasure.MahlerDiscriminant
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import TauCeti.NumberTheory.EffectiveBounds.Regulator
public import TauCeti.NumberTheory.NumberField.Global.Orders.Discriminant
public import TauCeti.NumberTheory.NumberField.Index.Discriminant

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Algebra.Module.ZLattice.AdaptedBasis
import TauCeti.Algebra.Module.ZLattice.GaugeBasis
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.NumberTheory.GeometryOfNumbers.MinkowskiSecond
import TauCeti.NumberTheory.NumberField.Units.FundamentalSystem
import TauCeti.NumberTheory.NumberField.Units.Log.Ball
import TauCeti.NumberTheory.NumberField.Units.Regulator.Basic

/-!
# Order Regulators and Pohst–Heuberger Discriminant Bound

This module defines the order unit group $\mathfrak{D}^\times \le \mathcal{O}_K^\times$, order
regulator $R_{\mathfrak{D}} = [\mathcal{O}_K^\times : \mathfrak{D}^\times \cdot \mu(K)] R_K$,
and logarithmic order unit lattice $\Lambda_{\mathfrak{D}}$ for an order $\mathfrak{D}$ of a
number field $K$, and proves **Theorem 7 (Pohst 1977 / Heuberger 1999)** of Tobias Hilgart,
*"On split families of Thue equations with linear recurrence sequences as factors"*
(`arXiv:2406.01111v1`):

For every totally real number field $K$ of degree $d = [K : \mathbb{Q}] \ge 4$ and every order
$\mathfrak{D}$ of $K$, there exists an explicit constant $c(d) > 0$ depending only on $d$ such
that $c(d) \log |d_{\mathfrak{D}}| \le R_{\mathfrak{D}}$.
-/

@[expose] public section

open Filter MeasureTheory Module NumberField NumberField.InfinitePlace NumberField.Units
open NumberField.Units.dirichletUnitTheorem Polynomial TauCeti.GlobalNumberFields
open TauCeti.NumberField TauCeti.NumberField.Units
open scoped BigOperators NumberField

namespace Papers.arxiv_2406_01111

section OrderRegulator

variable {K : Type*} [Field K] [NumberField K]

/-- The subgroup of `(𝓞 K)ˣ` consisting of units belonging (together with their inverse) to an
order `O : NumberFieldOrder K`. -/
def orderUnitsSubgroup (O : NumberFieldOrder K) : Subgroup (𝓞 K)ˣ where
  carrier := {u : (𝓞 K)ˣ | (u : 𝓞 K) ∈ O.toRingOfIntegers ∧
    ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) ∈ O.toRingOfIntegers}
  mul_mem' hu hv := ⟨O.toRingOfIntegers.mul_mem hu.1 hv.1, by
    rw [mul_inv_rev]; exact O.toRingOfIntegers.mul_mem hv.2 hu.2⟩
  one_mem' := ⟨O.toRingOfIntegers.one_mem, by simp⟩
  inv_mem' hu := ⟨hu.2, by simpa using hu.1⟩

/-- Every order's unit group has finite index in `(𝓞 K)ˣ` (via reduction modulo the nonzero
conductor ideal `O.conductor`). -/
theorem finiteIndex_orderUnitsSubgroup (O : NumberFieldOrder K) :
    (orderUnitsSubgroup O).FiniteIndex := by
  classical
  have hne : O.conductor ≠ ⊥ := O.conductor_ne_bot
  have : Finite (𝓞 K ⧸ O.conductor) := Ideal.finiteQuotientOfFreeOfNeBot O.conductor hne
  let φ : (𝓞 K)ˣ →* (𝓞 K ⧸ O.conductor)ˣ :=
    Units.map (Ideal.Quotient.mk O.conductor).toMonoidHom
  have hker : φ.ker ≤ orderUnitsSubgroup O := by
    intro u hu
    rw [MonoidHom.mem_ker, Units.ext_iff] at hu
    have hu1 : Ideal.Quotient.mk O.conductor (u : 𝓞 K) = Ideal.Quotient.mk O.conductor 1 := hu
    have huinv : Ideal.Quotient.mk O.conductor ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) =
        Ideal.Quotient.mk O.conductor 1 := by
      have hmul : Ideal.Quotient.mk O.conductor (u : 𝓞 K) *
          Ideal.Quotient.mk O.conductor ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) =
          Ideal.Quotient.mk O.conductor 1 := by
        rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [hu1, map_one, one_mul] at hmul
      exact hmul
    exact ⟨O.mem_toRingOfIntegers_of_mk_eq O.toRingOfIntegers.one_mem hu1,
      O.mem_toRingOfIntegers_of_mk_eq O.toRingOfIntegers.one_mem huinv⟩
  have hker_fin : φ.ker.FiniteIndex := inferInstance
  exact Subgroup.finiteIndex_of_le hker

/-- The regulator $R_{\mathfrak{D}} = [\mathcal{O}_K^\times : \mathfrak{D}^\times \cdot \mu(K)]
\cdot R_K$ of an order `O : NumberFieldOrder K`. -/
noncomputable def orderRegulator (O : NumberFieldOrder K) : ℝ :=
  ((orderUnitsSubgroup O ⊔ torsion K).index : ℝ) * regulator K

/-- Any family `v : Fin (rank K) → (𝓞 K)ˣ` whose units lie in `O` satisfies
$\text{regOfFamily}(v) = [\mathfrak{D}^\times \cdot \mu(K) : \langle v \rangle \cdot \mu(K)] \cdot
R_{\mathfrak{D}}$. -/
theorem regOfFamily_eq_relIndex_mul_orderRegulator (O : NumberFieldOrder K)
    {v : Fin (rank K) → (𝓞 K)ˣ} (hv : ∀ i, v i ∈ orderUnitsSubgroup O) :
    regOfFamily v =
      ((Subgroup.closure (Set.range v) ⊔ torsion K).relIndex
        (orderUnitsSubgroup O ⊔ torsion K) : ℝ) * orderRegulator O := by
  have hle : Subgroup.closure (Set.range v) ⊔ torsion K ≤ orderUnitsSubgroup O ⊔ torsion K :=
    sup_le_sup_right ((Subgroup.closure_le _).mpr (Set.range_subset_iff.mpr hv)) _
  have hidx : (Subgroup.closure (Set.range v) ⊔ torsion K).index =
      (Subgroup.closure (Set.range v) ⊔ torsion K).relIndex (orderUnitsSubgroup O ⊔ torsion K) *
        (orderUnitsSubgroup O ⊔ torsion K).index :=
    (Subgroup.relIndex_mul_index hle).symm
  have hdiv := regOfFamily_div_regulator v
  rw [div_eq_iff (regulator_ne_zero K), hidx, Nat.cast_mul, mul_assoc] at hdiv
  exact hdiv

/-- For any order `O`, $R_K \le R_{\mathfrak{D}}$. -/
theorem regulator_le_orderRegulator (O : NumberFieldOrder K) :
    regulator K ≤ orderRegulator O := by
  have := finiteIndex_orderUnitsSubgroup O
  have : (orderUnitsSubgroup O ⊔ torsion K).FiniteIndex :=
    Subgroup.finiteIndex_of_le le_sup_left
  have hpos : 1 ≤ (orderUnitsSubgroup O ⊔ torsion K).index :=
    Nat.one_le_iff_ne_zero.mpr Subgroup.index_ne_zero
  have hreal : (1 : ℝ) ≤ ((orderUnitsSubgroup O ⊔ torsion K).index : ℝ) := by exact_mod_cast hpos
  unfold orderRegulator
  exact le_mul_of_one_le_left (regulator_pos K).le hreal

/-- The logarithmic unit lattice $\Lambda_{\mathfrak{D}} \le \text{unitLattice } K$ of an order
`O : NumberFieldOrder K`. -/
noncomputable def orderUnitLattice (O : NumberFieldOrder K) : Submodule ℤ (logSpace K) :=
  Submodule.span ℤ (Set.range fun u : orderUnitsSubgroup O ↦
    logEmbedding K (Additive.ofMul (u : (𝓞 K)ˣ)))

theorem orderUnitLattice_le_unitLattice (O : NumberFieldOrder K) :
    orderUnitLattice O ≤ unitLattice K := by
  rw [orderUnitLattice, Submodule.span_le]
  rintro _ ⟨u, rfl⟩
  exact ⟨Additive.ofMul (u : (𝓞 K)ˣ), Submodule.mem_top, rfl⟩

theorem orderUnitLattice_toAddSubgroup (O : NumberFieldOrder K) :
    (orderUnitLattice O).toAddSubgroup =
      (orderUnitsSubgroup O).toAddSubgroup.map (logEmbedding K) := by
  ext y
  simp only [orderUnitLattice, Submodule.mem_toAddSubgroup, AddSubgroup.mem_map]
  constructor
  · intro hy
    induction hy using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨u, rfl⟩
      exact ⟨Additive.ofMul (u : (𝓞 K)ˣ), u.2, rfl⟩
    | zero => exact ⟨0, (orderUnitsSubgroup O).one_mem, map_zero _⟩
    | add _ _ _ _ ih1 ih2 =>
      rcases ih1 with ⟨u1, hu1, rfl⟩
      rcases ih2 with ⟨u2, hu2, rfl⟩
      exact ⟨u1 + u2, (orderUnitsSubgroup O).mul_mem hu1 hu2, map_add _ _ _⟩
    | smul a _ _ ih =>
      rcases ih with ⟨u, hu, rfl⟩
      exact ⟨a • u, (orderUnitsSubgroup O).zpow_mem hu a, map_zsmul _ _ _⟩
  · rintro ⟨u, hu, rfl⟩
    exact Submodule.subset_span ⟨⟨u.toMul, hu⟩, rfl⟩

/-- **Theorem 7 (Pohst 1977 / Heuberger 1999)**: for every totally real number field $K$ of
degree $d = [K : \mathbb{Q}] \ge 4$ and every order $\mathfrak{D}$ of $K$, there exists an explicit
constant $c(d) > 0$ depending only on $d$ such that
$c(d) \log |d_{\mathfrak{D}}| \le R_{\mathfrak{D}}$. -/
theorem pohst_heuberger_order_regulator_bound.{u} (d : ℕ) (hd : 4 ≤ d) :
    ∃ c > 0, ∀ (K : Type u) [Field K] [NumberField K] [NumberField.IsTotallyReal K],
      Module.finrank ℚ K = d →
      ∀ (O : NumberFieldOrder K),
        c * Real.log |(O.discr : ℝ)| ≤ orderRegulator O := by
  classical
  let r : ℕ := d - 1
  let hmin : ℝ := unitHeightLowerBound d
  have hhmin_pos : 0 < hmin := unitHeightLowerBound_pos d
  let C₁ : ℝ := ((r.factorial : ℝ) ^ 2) / ((2 : ℝ) ^ (r - 1) * hmin ^ (r - 1))
  have hC₁_pos : 0 < C₁ := by positivity
  let Rmin : ℝ := regulatorLowerBound d r
  have hRmin_pos : 0 < Rmin := regulatorLowerBound_pos d r
  let A : ℝ := 2 * (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) ^ 2 * (r : ℝ) * C₁)
  let B₀ : ℝ := (d : ℝ) * Real.log (d : ℝ) +
    2 * (d : ℝ) * ((d : ℝ) - 1) * Real.log 2
  have hA_pos : 0 < A := by
    have hd_real : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hd1_pos : 0 < (d : ℝ) - 1 := by linarith
    have hr_real : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
    dsimp [A]
    positivity
  let c : ℝ := 1 / (A + max B₀ 0 / Rmin + 1)
  refine ⟨c, by positivity, fun K _ _ _ hfin O ↦ ?_⟩
  have : DiscreteTopology (orderUnitLattice O) := by
    rw [← SetLike.isDiscrete_iff_discreteTopology]
    exact (inferInstance : DiscreteTopology (unitLattice K)).isDiscrete.mono
      (orderUnitLattice_le_unitLattice O)
  have : IsZLattice ℝ (orderUnitLattice O) := by
    refine ⟨eq_top_iff.mpr fun x _ ↦ ?_⟩
    have hx : x ∈ Submodule.span ℝ (unitLattice K : Set (logSpace K)) := by
      rw [IsZLattice.span_top]; exact Submodule.mem_top
    refine Submodule.span_le.mpr (fun v hv ↦ ?_) hx
    have := finiteIndex_orderUnitsSubgroup O
    let m : ℕ := (orderUnitsSubgroup O).index
    have hm_pos : 0 < m := Nat.pos_of_ne_zero Subgroup.index_ne_zero
    have hm_real : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    rcases hv with ⟨u, _, rfl⟩
    have hu_pow : u.toMul ^ m ∈ orderUnitsSubgroup O :=
      Subgroup.pow_index_mem (orderUnitsSubgroup O) u.toMul
    have hmem_lat : logEmbedding K (Additive.ofMul (u.toMul ^ m)) ∈ orderUnitLattice O := by
      rw [← Submodule.mem_toAddSubgroup, orderUnitLattice_toAddSubgroup, AddSubgroup.mem_map]
      exact ⟨Additive.ofMul (u.toMul ^ m), hu_pow, rfl⟩
    have hsmul_eq : (m : ℝ) • logEmbedding K u = logEmbedding K (Additive.ofMul (u.toMul ^ m)) := by
      rw [Nat.cast_smul_eq_nsmul ℝ m, ← map_nsmul]
      rfl
    have hv_eq : logEmbedding K u =
        ((m : ℝ)⁻¹) • logEmbedding K (Additive.ofMul (u.toMul ^ m)) := by
      rw [← hsmul_eq, inv_smul_smul₀ hm_real]
    change (logEmbedding K) u ∈ Submodule.span ℝ (orderUnitLattice O : Set (logSpace K))
    rw [hv_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hmem_lat)
  have hcovolume :
      ZLattice.covolume (E := logSpace K) (orderUnitLattice O) = orderRegulator O := by
    have := finiteIndex_orderUnitsSubgroup O
    have : (orderUnitsSubgroup O ⊔ torsion K).FiniteIndex :=
      Subgroup.finiteIndex_of_le le_sup_left
    have hrel : (orderUnitLattice O).toAddSubgroup.relIndex (unitLattice K).toAddSubgroup =
        (orderUnitsSubgroup O ⊔ torsion K).index := by
      have hlat : (unitLattice K).toAddSubgroup =
          (⊤ : AddSubgroup (Additive (𝓞 K)ˣ)).map (logEmbedding K) := by
        ext; simp [unitLattice]
      rw [orderUnitLattice_toAddSubgroup, hlat, AddSubgroup.relIndex_map_map, logEmbedding_ker,
        top_sup_eq, AddSubgroup.relIndex_top_right, ← OrderIso.map_sup,
        Subgroup.index_toAddSubgroup]
    have hdiv := ZLattice.covolume_div_covolume_eq_relIndex
      (orderUnitLattice O) (unitLattice K) (orderUnitLattice_le_unitLattice O)
    rw [hrel, ← regulator, div_eq_iff (regulator_ne_zero K)] at hdiv
    exact hdiv
  have hrank : rank K = r := by
    have hcardW : Fintype.card (InfinitePlace K) = d := by
      rw [IsTotallyReal.finrank K, nrRealPlaces] at hfin
      have hsub_card :
          Fintype.card {w : InfinitePlace K // w.IsReal} =
            Fintype.card (InfinitePlace K) :=
        Fintype.card_of_subtype Finset.univ fun w ↦
          ⟨fun _ ↦ IsTotallyReal.isReal w, fun _ ↦ Finset.mem_univ w⟩
      omega
    have hcompl : rank K = Fintype.card (InfinitePlace K) - 1 := by
      simp [Units.rank]
    omega
  have hR_ge_Rmin : Rmin ≤ orderRegulator O := by
    have h1 := regulatorLowerBound_le_regulator K
    rw [hfin, hrank] at h1
    exact h1.trans (regulator_le_orderRegulator O)
  have hR_pos : 0 < orderRegulator O := lt_of_lt_of_le hRmin_pos hR_ge_Rmin
  -- Minkowski's second theorem + Cassels' basis lemma on `orderUnitLattice O`
  let B : ConvexBody (logSpace K) :=
    ⟨logBall K, convex_logBall K, isCompact_logBall K, ⟨0, by simp⟩⟩
  have hBc : (B : Set (logSpace K)) = logBall K := ConvexBody.coe_mk _ _ _ _
  have hB : (0 : logSpace K) ∈ interior (B : Set (logSpace K)) :=
    hBc ▸ zero_mem_interior_logBall K
  have hmink := ZLattice.prod_successiveMin_mul_measureReal_le_two_pow_mul_covolume
    (orderUnitLattice O) (K := B) (hKs := fun x hx ↦ by
      rw [← SetLike.mem_coe, hBc] at hx ⊢
      exact (neg_mem_logBall K x).2 hx)
  obtain ⟨b₀, hb₀_prod⟩ := ZLattice.exists_basis_prod_gauge_le_prod_successiveMin
    (orderUnitLattice O) (K := B) hB (fun x hx ↦ by
      rw [← SetLike.mem_coe, hBc] at hx ⊢
      exact (neg_mem_logBall K x).2 hx)
  let e : Fin (finrank ℝ (logSpace K)) ≃ Fin r :=
    finCongr ((Units.finrank_eq_rank K).trans hrank)
  let b : Basis (Fin r) ℤ ↥(orderUnitLattice O) := b₀.reindex e
  have hb_prod : ∏ i : Fin r, ∑ w, |(b i : logSpace K) w| ≤
      ((r.factorial : ℝ) ^ 2) / (2 : ℝ) ^ (r - 1) * orderRegulator O := by
    have h1 : ∏ i : Fin r, ∑ w, |(b i : logSpace K) w| ≤
        ((r.factorial : ℝ) / 2 ^ (r - 1)) *
          ∏ j : Fin (finrank ℝ (logSpace K)), ZLattice.successiveMin (orderUnitLattice O) B j := by
      have hprod_b : ∏ i : Fin r, ∑ w, |(b i : logSpace K) w| =
          ∏ j : Fin (finrank ℝ (logSpace K)), gauge (B : Set (logSpace K)) (b₀ j : logSpace K) := by
        rw [← e.prod_comp]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        simp [b, hBc, gauge_logBall]
      have hfr : finrank ℝ (logSpace K) = r := (Units.finrank_eq_rank K).trans hrank
      calc ∏ i : Fin r, ∑ w, |(b i : logSpace K) w|
          = ∏ j : Fin (finrank ℝ (logSpace K)),
              gauge (B : Set (logSpace K)) (b₀ j : logSpace K) := hprod_b
        _ ≤ ((finrank ℝ (logSpace K)).factorial : ℝ) / 2 ^ (finrank ℝ (logSpace K) - 1) *
              ∏ j : Fin (finrank ℝ (logSpace K)), ZLattice.successiveMin (orderUnitLattice O) B j :=
            hb₀_prod
        _ = ((r.factorial : ℝ) / 2 ^ (r - 1)) *
              ∏ j : Fin (finrank ℝ (logSpace K)), ZLattice.successiveMin (orderUnitLattice O) B j :=
            congrArg (fun m : ℕ ↦ ((m.factorial : ℝ) / 2 ^ (m - 1)) *
              ∏ j : Fin (finrank ℝ (logSpace K)),
                ZLattice.successiveMin (orderUnitLattice O) B j) hfr
    have h2 : ∏ j : Fin (finrank ℝ (logSpace K)), ZLattice.successiveMin (orderUnitLattice O) B j ≤
        (r.factorial : ℝ) * orderRegulator O := by
      rw [← hcovolume]
      have hvol : MeasureTheory.volume.real (B : Set (logSpace K)) =
          (2 : ℝ) ^ r / (r.factorial : ℝ) := by
        rw [MeasureTheory.measureReal_def, hBc, volume_logBall, hrank,
          ENNReal.toReal_ofReal (by positivity)]
      rw [hvol] at hmink
      conv_rhs at hmink => rw [Units.finrank_eq_rank, hrank]
      rw [div_eq_mul_inv, mul_comm ((2 : ℝ) ^ r), ← mul_assoc, mul_comm _ ((2 : ℝ) ^ r)] at hmink
      have hdiv2 : (∏ j, ZLattice.successiveMin (orderUnitLattice O) B j) *
          (r.factorial : ℝ)⁻¹ ≤ ZLattice.covolume (orderUnitLattice O) :=
        le_of_mul_le_mul_left hmink (by positivity)
      rwa [← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm] at hdiv2
    calc ∏ i : Fin r, ∑ w, |(b i : logSpace K) w|
        ≤ ((r.factorial : ℝ) / 2 ^ (r - 1)) *
            ∏ j : Fin (finrank ℝ (logSpace K)),
              ZLattice.successiveMin (orderUnitLattice O) B j := h1
      _ ≤ ((r.factorial : ℝ) / 2 ^ (r - 1)) * ((r.factorial : ℝ) * orderRegulator O) := by
          gcongr
      _ = ((r.factorial : ℝ) ^ 2) / (2 : ℝ) ^ (r - 1) * orderRegulator O := by ring
  -- Lift each basis vector `b i` to a unit `ε i ∈ orderUnitsSubgroup O`
  have hb_mem : ∀ i : Fin r, ∃ u : orderUnitsSubgroup O,
      logEmbedding K (Additive.ofMul (u : (𝓞 K)ˣ)) = (b i : logSpace K) := by
    intro i
    have hm : (b i : logSpace K) ∈ (orderUnitLattice O).toAddSubgroup := (b i).2
    rw [orderUnitLattice_toAddSubgroup, AddSubgroup.mem_map] at hm
    rcases hm with ⟨u, hu, heq⟩
    exact ⟨⟨u.toMul, hu⟩, heq⟩
  choose ε hε using hb_mem
  have hb_li : LinearIndependent ℝ (fun i : Fin r ↦ (b i : logSpace K)) := by
    have hspan : Submodule.span ℝ (Set.range (fun i : Fin r ↦ (b i : logSpace K))) = ⊤ := by
      refine eq_top_iff.mpr fun x _ ↦ ?_
      have hx : x ∈ Submodule.span ℝ (orderUnitLattice O : Set (logSpace K)) := by
        rw [IsZLattice.span_top]; exact Submodule.mem_top
      refine Submodule.span_le.mpr (fun y hy ↦ ?_) hx
      have hy_eq : y = ∑ i : Fin r, (b.repr ⟨y, hy⟩ i : ℝ) • (b i : logSpace K) := by
        have h1 := congrArg Subtype.val (b.sum_repr ⟨y, hy⟩)
        simpa only [Submodule.coe_sum, SetLike.val_smul, Int.cast_smul_eq_zsmul] using h1.symm
      rw [hy_eq]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [linearIndependent_iff_card_eq_finrank_span]
    unfold Set.finrank
    rw [hspan, finrank_top, Fintype.card_fin, Units.finrank_eq_rank, hrank]
  have hε_height : ∀ i : Fin r, hmin ≤ ∑ w, |(b i : logSpace K) w| := by
    intro i
    have hne0 : (b i : logSpace K) ≠ 0 := hb_li.ne_zero i
    have hut : (ε i : (𝓞 K)ˣ) ∉ torsion K := by
      intro ht
      obtain ⟨m, hm_pos, hm_eq⟩ := isOfFinOrder_iff_pow_eq_one.mp ht
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have hsmul0 : (m : ℝ) • (b i : logSpace K) = 0 := by
        rw [← hε i, Nat.cast_smul_eq_nsmul, ← map_nsmul, ← ofMul_pow, hm_eq, ofMul_one, map_zero]
      exact hne0 ((smul_eq_zero.mp hsmul0).resolve_left hm0)
    have h1 := unitHeightLowerBound_le_logHeight₁ hut
    rw [hfin] at h1
    exact h1.trans ((logHeight₁_le_sum_abs_logEmbedding (ε i : (𝓞 K)ˣ)).trans_eq (by rw [hε i]))
  have hb_upper : ∀ i : Fin r, ∑ w, |(b i : logSpace K) w| ≤ C₁ * orderRegulator O := by
    intro i
    have hprod_split :
        (∑ w, |(b i : logSpace K) w|) *
          (∏ j ∈ Finset.univ.erase i, ∑ w, |(b j : logSpace K) w|) =
        ∏ j : Fin r, ∑ w, |(b j : logSpace K) w| :=
      Finset.mul_prod_erase Finset.univ (fun j ↦ ∑ w, |(b j : logSpace K) w|) (Finset.mem_univ i)
    have hrest : hmin ^ (r - 1) ≤
        ∏ j ∈ Finset.univ.erase i, ∑ w, |(b j : logSpace K) w| := by
      calc hmin ^ (r - 1)
          = ∏ _j ∈ Finset.univ.erase i, hmin := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
              Fintype.card_fin]
        _ ≤ ∏ j ∈ Finset.univ.erase i, ∑ w, |(b j : logSpace K) w| :=
            Finset.prod_le_prod₀ (fun _ _ ↦ hhmin_pos.le) fun j _ ↦ hε_height j
    have hmul : (∑ w, |(b i : logSpace K) w|) * hmin ^ (r - 1) ≤
        ((r.factorial : ℝ) ^ 2) / (2 : ℝ) ^ (r - 1) * orderRegulator O := by
      calc (∑ w, |(b i : logSpace K) w|) * hmin ^ (r - 1)
          ≤ (∑ w, |(b i : logSpace K) w|) *
              ∏ j ∈ Finset.univ.erase i, ∑ w, |(b j : logSpace K) w| :=
            mul_le_mul_of_nonneg_left hrest (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        _ = ∏ j : Fin r, ∑ w, |(b j : logSpace K) w| := hprod_split
        _ ≤ ((r.factorial : ℝ) ^ 2) / (2 : ℝ) ^ (r - 1) * orderRegulator O := hb_prod
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc (∑ w, |(b i : logSpace K) w|) * ((2 : ℝ) ^ (r - 1) * hmin ^ (r - 1))
        = (2 : ℝ) ^ (r - 1) * ((∑ w, |(b i : logSpace K) w|) * hmin ^ (r - 1)) := by ring
      _ ≤ (2 : ℝ) ^ (r - 1) * (((r.factorial : ℝ) ^ 2) / (2 : ℝ) ^ (r - 1) * orderRegulator O) := by
          gcongr
      _ = (r.factorial : ℝ) ^ 2 * orderRegulator O := by field_simp
  -- Construct a primitive unit `η ∈ orderUnitsSubgroup O` with `d` distinct conjugates
  have hex_m : ∃ m : Fin r → ℕ, (∀ i, m i ≤ d ^ 2) ∧
      ∀ w₁ w₂ : InfinitePlace K, w₁ ≠ w₂ →
        ∑ i : Fin r, (m i : ℝ) *
          (logSpaceExtend K (b i : logSpace K) w₁ -
            logSpaceExtend K (b i : logSpace K) w₂) ≠ 0 := by
    -- Grid counting on `S = Finset.range (d^2 + 1)`
    let S : Finset ℕ := Finset.range (d ^ 2 + 1)
    let Ω : Finset (Fin r → ℕ) := Fintype.piFinset fun _ ↦ S
    have hΩ_card : Ω.card = (d ^ 2 + 1) ^ r := by simp [Ω, S, Fintype.card_piFinset]
    let pairs : Finset (InfinitePlace K × InfinitePlace K) :=
      Finset.univ.filter fun p ↦ p.1 ≠ p.2
    have hpairs_card : pairs.card < d ^ 2 := by
      have hcardW : Fintype.card (InfinitePlace K) = d := by
        rw [IsTotallyReal.finrank K, nrRealPlaces] at hfin
        have hsub_card :
            Fintype.card {w : InfinitePlace K // w.IsReal} =
              Fintype.card (InfinitePlace K) :=
          Fintype.card_of_subtype Finset.univ fun w ↦
            ⟨fun _ ↦ IsTotallyReal.isReal w, fun _ ↦ Finset.mem_univ w⟩
        omega
      have hlt : pairs.card < (Finset.univ : Finset (InfinitePlace K × InfinitePlace K)).card := by
        refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ ?_⟩
        obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
        have hw := hsub (Finset.mem_univ (w, w))
        simp [pairs] at hw
      have huniv_card :
          (Finset.univ : Finset (InfinitePlace K × InfinitePlace K)).card = d ^ 2 := by
        simp [Fintype.card_prod, hcardW, sq]
      omega
    -- For each distinct pair `(w₁, w₂)`, at least one basis vector `b i` separates `w₁` and `w₂`
    have hsep : ∀ p ∈ pairs, ∃ i₀ : Fin r,
        logSpaceExtend K (b i₀ : logSpace K) p.1 -
          logSpaceExtend K (b i₀ : logSpace K) p.2 ≠ 0 := by
      intro p hp
      have hp_ne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      by_contra! hall
      let y₀ : logSpace K := fun w ↦
        (if w.1 = p.1 then (1 : ℝ) else 0) - (if w.1 = p.2 then 1 else 0)
      let hb_basis : Basis (Fin r) ℝ (logSpace K) :=
        basisOfLinearIndependentOfCardEqFinrank' (fun i : Fin r ↦ (b i : logSpace K)) hb_li
          (by rw [Fintype.card_fin, Units.finrank_eq_rank, hrank])
      have hy₀_span : y₀ = ∑ i : Fin r, hb_basis.repr y₀ i • (b i : logSpace K) := by
        conv_lhs => rw [← hb_basis.sum_repr y₀]
        dsimp [hb_basis]
        simp
      have hφ_y₀ : logSpaceExtend K y₀ p.1 - logSpaceExtend K y₀ p.2 = 0 := by
        rw [hy₀_span]
        simp only [map_sum, Finset.sum_apply, LinearMap.map_smul, Pi.smul_apply,
          smul_eq_mul, ← Finset.sum_sub_distrib, ← mul_sub, hall, mul_zero, Finset.sum_const_zero]
      have hφ_ne : logSpaceExtend K y₀ p.1 - logSpaceExtend K y₀ p.2 ≠ 0 := by
        by_cases h1 : p.1 = w₀
        · have h2 : p.2 ≠ w₀ := fun h ↦ hp_ne (h1.trans h.symm)
          rw [h1, logSpaceExtend_apply_w₀, logSpaceExtend_apply_val y₀ ⟨p.2, h2⟩]
          have hsum_y₀ : ∑ w : {w : InfinitePlace K // w ≠ w₀}, y₀ w = -1 := by
            simp only [y₀, h1, Finset.sum_sub_distrib]
            have hzero : ∑ w : {w : InfinitePlace K // w ≠ w₀},
                (if w.1 = w₀ then (1 : ℝ) else 0) = 0 :=
              Finset.sum_eq_zero fun w _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h w.2
            have hone : ∑ w : {w : InfinitePlace K // w ≠ w₀},
                (if w.1 = p.2 then (1 : ℝ) else 0) = 1 := by
              rw [Finset.sum_eq_single ⟨p.2, h2⟩]
              · simp
              · intro w _ hw
                exact ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h) hw
              · intro h; exact absurd (Finset.mem_univ _) h
            linarith
          have hy₀_p2 : y₀ ⟨p.2, h2⟩ = -1 := by simp [y₀, h1, h2]
          linarith
        · by_cases h2 : p.2 = w₀
          · rw [h2, logSpaceExtend_apply_val y₀ ⟨p.1, h1⟩, logSpaceExtend_apply_w₀]
            have hsum_y₀ : ∑ w : {w : InfinitePlace K // w ≠ w₀}, y₀ w = 1 := by
              simp only [y₀, h2, Finset.sum_sub_distrib]
              have hone : ∑ w : {w : InfinitePlace K // w ≠ w₀},
                  (if w.1 = p.1 then (1 : ℝ) else 0) = 1 := by
                rw [Finset.sum_eq_single ⟨p.1, h1⟩]
                · simp
                · intro w _ hw
                  exact ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h) hw
                · intro h; exact absurd (Finset.mem_univ _) h
              have hzero : ∑ w : {w : InfinitePlace K // w ≠ w₀},
                  (if w.1 = w₀ then (1 : ℝ) else 0) = 0 :=
                Finset.sum_eq_zero fun w _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h w.2
              linarith
            have hy₀_p1 : y₀ ⟨p.1, h1⟩ = 1 := by simp [y₀, h1, h2]
            linarith
          · rw [logSpaceExtend_apply_val y₀ ⟨p.1, h1⟩, logSpaceExtend_apply_val y₀ ⟨p.2, h2⟩]
            have hy₀_p1 : y₀ ⟨p.1, h1⟩ = 1 := by simp [y₀, hp_ne]
            have hy₀_p2 : y₀ ⟨p.2, h2⟩ = -1 := by simp [y₀, hp_ne.symm]
            linarith
      exact hφ_ne hφ_y₀
    choose i₀ hi₀ using hsep
    let bad (p : InfinitePlace K × InfinitePlace K) : Finset (Fin r → ℕ) :=
      Ω.filter fun m ↦ ∑ i : Fin r, (m i : ℝ) *
        (logSpaceExtend K (b i : logSpace K) p.1 - logSpaceExtend K (b i : logSpace K) p.2) = 0
    have hbad_card : ∀ p ∈ pairs, (bad p).card ≤ (d ^ 2 + 1) ^ (r - 1) := by
      intro p hp
      let idx := i₀ p hp
      let proj : (Fin r → ℕ) → (Finset.univ.erase idx → ℕ) := fun m j ↦ m j.1
      let Ω' : Finset (Finset.univ.erase idx → ℕ) := Fintype.piFinset fun _ ↦ S
      have hinj : Set.InjOn proj (bad p) := by
        intro m₁ hm₁ m₂ hm₂ hproj
        have h1 := (Finset.mem_filter.mp hm₁).2
        have h2 := (Finset.mem_filter.mp hm₂).2
        ext i
        by_cases hi : i = idx
        · rw [hi]
          have hrest_eq : ∑ j ∈ Finset.univ.erase idx, (m₁ j : ℝ) *
              (logSpaceExtend K (b j : logSpace K) p.1 -
                logSpaceExtend K (b j : logSpace K) p.2) =
              ∑ j ∈ Finset.univ.erase idx, (m₂ j : ℝ) *
              (logSpaceExtend K (b j : logSpace K) p.1 -
                logSpaceExtend K (b j : logSpace K) p.2) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hmj := congrFun hproj ⟨j, hj⟩
            dsimp [proj] at hmj
            rw [hmj]
          have hs1 := Finset.add_sum_erase Finset.univ
            (fun j : Fin r ↦ (m₁ j : ℝ) *
              (logSpaceExtend K (b j : logSpace K) p.1 - logSpaceExtend K (b j : logSpace K) p.2))
            (Finset.mem_univ idx)
          have hs2 := Finset.add_sum_erase Finset.univ
            (fun j : Fin r ↦ (m₂ j : ℝ) *
              (logSpaceExtend K (b j : logSpace K) p.1 - logSpaceExtend K (b j : logSpace K) p.2))
            (Finset.mem_univ idx)
          have hmul : ((m₁ idx : ℝ) - (m₂ idx : ℝ)) *
              (logSpaceExtend K (b idx : logSpace K) p.1 -
                logSpaceExtend K (b idx : logSpace K) p.2) = 0 := by
            linarith
          have hsub0 : (m₁ idx : ℝ) = (m₂ idx : ℝ) :=
            sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (hi₀ p hp))
          exact Nat.cast_injective hsub0
        · exact congrFun hproj ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩
      have himg : (bad p).image proj ⊆ Ω' := by
        intro f hf
        rcases Finset.mem_image.mp hf with ⟨m, hm, rfl⟩
        rw [Fintype.mem_piFinset]
        intro j
        exact (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hm).1) j.1
      calc (bad p).card = ((bad p).image proj).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ Ω'.card := Finset.card_le_card himg
        _ = (d ^ 2 + 1) ^ (r - 1) := by
            simp [Ω', S, Fintype.card_piFinset, Finset.card_erase_of_mem (Finset.mem_univ idx)]
    have hunion_lt : (pairs.biUnion bad).card < Ω.card := by
      have h1 : (pairs.biUnion bad).card ≤ ∑ p ∈ pairs, (bad p).card := Finset.card_biUnion_le
      have h2 : ∑ p ∈ pairs, (bad p).card ≤ pairs.card * (d ^ 2 + 1) ^ (r - 1) := by
        calc ∑ p ∈ pairs, (bad p).card
            ≤ ∑ _p ∈ pairs, (d ^ 2 + 1) ^ (r - 1) := Finset.sum_le_sum hbad_card
          _ = pairs.card * (d ^ 2 + 1) ^ (r - 1) := by simp
      have hpow_pos : 0 < (d ^ 2 + 1) ^ (r - 1) := pow_pos (by positivity) _
      have hr_eq : r = (r - 1) + 1 := by omega
      calc (pairs.biUnion bad).card
          ≤ pairs.card * (d ^ 2 + 1) ^ (r - 1) := h1.trans h2
        _ < (d ^ 2 + 1) * (d ^ 2 + 1) ^ (r - 1) :=
            Nat.mul_lt_mul_of_pos_right (by omega) hpow_pos
        _ = (d ^ 2 + 1) ^ r := by conv_rhs => rw [hr_eq, pow_succ']
        _ = Ω.card := hΩ_card.symm
    obtain ⟨m, hmΩ, hm_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion_lt
    refine ⟨m, fun i ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hmΩ i)), ?_⟩
    intro w₁ w₂ hw
    have hp : (w₁, w₂) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
    intro heq
    apply hm_not_bad
    exact Finset.mem_biUnion.mpr ⟨(w₁, w₂), hp, Finset.mem_filter.mpr ⟨hmΩ, heq⟩⟩
  obtain ⟨m, hm_le, hm_sep⟩ := hex_m
  let η : orderUnitsSubgroup O := ∏ i : Fin r, (ε i) ^ (m i)
  let ηU : (𝓞 K)ˣ := η.1
  let ηK : K := (ηU : K)
  have hlog_η : logEmbedding K (Additive.ofMul ηU) =
      ∑ i : Fin r, (m i : ℝ) • (b i : logSpace K) := by
    have hη_prod : ηU = ∏ i : Fin r, (ε i).1 ^ m i := by
      dsimp [ηU, η]
      push_cast
      rfl
    rw [hη_prod, ofMul_prod, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ofMul_pow, map_nsmul, hε i, Nat.cast_smul_eq_nsmul]
  -- All `d` real embeddings of `ηK` are pairwise distinct
  have hη_inj : Function.Injective (fun φ : K →+* ℝ ↦ φ ηK) := by
    intro φ₁ φ₂ hφ
    by_contra hne
    let w₁ : InfinitePlace K := InfinitePlace.mk (Complex.ofRealHom.comp φ₁)
    let w₂ : InfinitePlace K := InfinitePlace.mk (Complex.ofRealHom.comp φ₂)
    have hw_ne : w₁ ≠ w₂ := by
      intro hw_eq
      rcases InfinitePlace.mk_eq_iff.mp hw_eq with h | h
      · apply hne
        ext x
        have hx := RingHom.congr_fun h x
        simpa using hx
      · apply hne
        ext x
        have hx := RingHom.congr_fun h x
        simp only [RingHom.comp_apply, Complex.ofRealHom_eq_coe,
          NumberField.ComplexEmbedding.conjugate_coe_eq, Complex.conj_ofReal] at hx
        exact Complex.ofReal_injective hx
    have hw_val_eq : w₁ ηK = w₂ ηK := by
      dsimp only at hφ
      have h1 : w₁ ηK = |φ₁ ηK| := by simp [w₁, InfinitePlace.apply, Real.norm_eq_abs]
      have h2 : w₂ ηK = |φ₂ ηK| := by simp [w₂, InfinitePlace.apply, Real.norm_eq_abs]
      rw [h1, h2, hφ]
    have hdiff0 : logSpaceExtend K (logEmbedding K (Additive.ofMul ηU)) w₁ -
        logSpaceExtend K (logEmbedding K (Additive.ofMul ηU)) w₂ = 0 := by
      rw [logSpaceExtend_logEmbedding]
      dsimp only
      change (w₁.mult : ℝ) * Real.log (w₁ ηK) - (w₂.mult : ℝ) * Real.log (w₂ ηK) = 0
      rw [IsTotallyReal.mult_eq w₁, IsTotallyReal.mult_eq w₂, hw_val_eq, sub_self]
    simp only [hlog_η, map_sum, Finset.sum_apply, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul,
      ← Finset.sum_sub_distrib, ← mul_sub] at hdiff0
    exact hm_sep w₁ w₂ hw_ne hdiff0
  -- Hence `ℚ(ηK) = K`, so `⟨(ηU : 𝓞 K), ...⟩` is an `IntegralPrimitiveElement K`
  have hη_prim : Algebra.adjoin ℚ ({ηK} : Set K) = ⊤ := by
    have hle : (minpoly ℚ ηK).natDegree ≤ d := by
      rw [← hfin]; exact minpoly.natDegree_le _
    have hge : d ≤ (minpoly ℚ ηK).natDegree := by
      have hcard_le : d ≤ Fintype.card (K →+* ℝ) := by
        have hnr : nrRealPlaces K = d := by
          rw [IsTotallyReal.finrank K] at hfin; exact hfin
        have him_zero : ∀ (w : {w : InfinitePlace K // w.IsReal}) (x : K),
            (w.1.embedding x).im = 0 := by
          intro w x
          have hw : NumberField.ComplexEmbedding.conjugate w.1.embedding = w.1.embedding :=
            InfinitePlace.isReal_iff.mp w.2
          have him := congrArg (fun φ : K →+* ℂ ↦ (φ x).im) hw
          simp at him
          linarith
        let toReal : {w : InfinitePlace K // w.IsReal} → (K →+* ℝ) :=
          fun w ↦
            { toFun := fun x ↦ (w.1.embedding x).re
              map_one' := by simp
              map_mul' := fun x y ↦ by
                simp [Complex.mul_re, him_zero w x]
              map_zero' := by simp
              map_add' := fun x y ↦ by simp }
        have hinj_emb : Function.Injective toReal := by
          intro w₁ w₂ h
          apply Subtype.ext
          rw [← w₁.1.mk_embedding, ← w₂.1.mk_embedding]
          congr 1
          ext x
          have hre : (w₁.1.embedding x).re = (w₂.1.embedding x).re := RingHom.congr_fun h x
          exact Complex.ext hre ((him_zero w₁ x).trans (him_zero w₂ x).symm)
        rw [← hnr]
        exact Fintype.card_le_of_injective toReal hinj_emb
      have hsub : Finset.univ.image (fun φ : K →+* ℝ ↦ φ ηK) ⊆
          ((minpoly ℚ ηK).map (algebraMap ℚ ℝ)).roots.toFinset := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨φ, _, rfl⟩
        have hint := IsIntegral.of_finite ℚ ηK
        have hmonic : ((minpoly ℚ ηK).map (algebraMap ℚ ℝ)).Monic :=
          (minpoly.monic hint).map _
        have hcomp : φ.comp (algebraMap ℚ K) = algebraMap ℚ ℝ := RingHom.ext fun q ↦ by simp
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hmonic.ne_zero, Polynomial.IsRoot,
          Polynomial.eval_map, ← hcomp, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def,
          minpoly.aeval, map_zero]
      calc d ≤ Fintype.card (K →+* ℝ) := hcard_le
        _ = (Finset.univ.image (fun φ : K →+* ℝ ↦ φ ηK)).card :=
            (Finset.card_image_of_injective _ hη_inj).symm
        _ ≤ ((minpoly ℚ ηK).map (algebraMap ℚ ℝ)).roots.toFinset.card :=
            Finset.card_le_card hsub
        _ ≤ ((minpoly ℚ ηK).map (algebraMap ℚ ℝ)).roots.card :=
            Multiset.toFinset_card_le _
        _ ≤ ((minpoly ℚ ηK).map (algebraMap ℚ ℝ)).natDegree :=
            Polynomial.card_roots' _
        _ = (minpoly ℚ ηK).natDegree :=
            (minpoly.monic (IsIntegral.of_finite ℚ ηK)).natDegree_map _
    have hdeg_eq : (minpoly ℚ ηK).natDegree = d := by omega
    apply Subalgebra.toSubmodule_injective
    apply Submodule.eq_top_of_finrank_eq
    let hpb := Algebra.adjoin.powerBasis' (IsIntegral.of_finite ℚ ηK)
    change Module.finrank ℚ (Algebra.adjoin ℚ ({ηK} : Set K)) = Module.finrank ℚ K
    rw [Module.finrank_eq_card_basis hpb.basis, Fintype.card_fin]
    exact (Algebra.adjoin.powerBasis'_dim (IsIntegral.of_finite ℚ ηK)).trans
      (hdeg_eq.trans hfin.symm)
  let θ : IntegralPrimitiveElement K := ⟨(ηU : 𝓞 K), hη_prim⟩
  -- `O.index ∣ θ.index`, so `|O.discr| ≤ θ.index ^ 2 * |discr K|`
  have hidx_dvd : O.index ∣ θ.index := by
    have hadj_sub : θ.adjoin ≤ O.toRingOfIntegers := by
      rw [θ.adjoin_def]
      exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr η.2.1)
    have hadj_le : (Subalgebra.toSubmodule θ.adjoin).toAddSubgroup ≤
        (Subalgebra.toSubmodule O.toRingOfIntegers).toAddSubgroup :=
      fun _ hx ↦ hadj_sub hx
    rw [O.index_eq_addSubgroup_index, θ.index_def]
    exact AddSubgroup.index_dvd_of_le hadj_le
  have hdiscr_le : |(O.discr : ℝ)| ≤ (θ.index : ℝ) ^ 2 * |(NumberField.discr K : ℝ)| := by
    rw [O.discr_eq_index_sq_mul, Int.cast_mul, Int.cast_pow, Int.cast_natCast, abs_mul,
      abs_of_nonneg (sq_nonneg (O.index : ℝ))]
    have h1 : (O.index : ℝ) ≤ (θ.index : ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_dvd θ.index_pos hidx_dvd)
    gcongr
  -- Bound `absLogHeight₁ (θ.1 : K)` in terms of `orderRegulator O`
  have hθ_ht : absLogHeight₁ (θ.1 : K) ≤
      ((d : ℝ) ^ 2 * (r : ℝ) * C₁) * orderRegulator O := by
    have h1 : Height.logHeight₁ ηK ≤ ∑ w, |logEmbedding K (Additive.ofMul ηU) w| :=
      logHeight₁_le_sum_abs_logEmbedding ηU
    have h2 : ∑ w, |logEmbedding K (Additive.ofMul ηU) w| ≤
        (d : ℝ) ^ 2 * (r : ℝ) * C₁ * orderRegulator O := by
      rw [hlog_η]
      calc ∑ w, |(∑ i : Fin r, (m i : ℝ) • (b i : logSpace K)) w|
          ≤ ∑ w, ∑ i : Fin r, |(m i : ℝ) * (b i : logSpace K) w| := by
            refine Finset.sum_le_sum fun w _ ↦ ?_
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            exact Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin r, (m i : ℝ) * ∑ w, |(b i : logSpace K) w| := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        _ ≤ ∑ _i : Fin r, ((d : ℝ) ^ 2 * (C₁ * orderRegulator O)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hmi : (m i : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast hm_le i
            exact mul_le_mul hmi (hb_upper i) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
              (by positivity)
        _ = (d : ℝ) ^ 2 * (r : ℝ) * C₁ * orderRegulator O := by
            simp [mul_assoc, mul_left_comm, mul_comm]
    rw [absLogHeight₁_eq_div, hfin]
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    calc Height.logHeight₁ (θ.1 : K) / (d : ℝ)
        ≤ Height.logHeight₁ (θ.1 : K) / 1 :=
          div_le_div_of_nonneg_left (Height.zero_le_logHeight₁ _) zero_lt_one hd1
      _ = Height.logHeight₁ ηK := div_one _
      _ ≤ ((d : ℝ) ^ 2 * (r : ℝ) * C₁) * orderRegulator O := h1.trans h2
  have hsilv :=
    PaperLib.NumberField.IntegralPrimitiveElement.log_index_sq_mul_abs_discr_sub_le_absLogHeight₁
      θ (by omega : 2 ≤ finrank ℚ K)
  rw [hfin] at hsilv
  have hdiscr_pos : 0 < |(O.discr : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr O.discr_ne_zero)
  have hlog_le : Real.log |(O.discr : ℝ)| ≤
      Real.log ((θ.index : ℝ) ^ 2 * |(NumberField.discr K : ℝ)|) :=
    Real.log_le_log hdiscr_pos hdiscr_le
  have hd_real : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1_pos : 0 < (d : ℝ) - 1 := by linarith
  have hden_pos : 0 < 2 * (d : ℝ) * ((d : ℝ) - 1) := by positivity
  have hfinal_log : Real.log |(O.discr : ℝ)| ≤ A * orderRegulator O + B₀ := by
    rw [div_le_iff₀ hden_pos] at hsilv
    have hmul_ht : absLogHeight₁ (θ.1 : K) * (2 * (d : ℝ) * ((d : ℝ) - 1)) ≤
        A * orderRegulator O := by
      dsimp [A]
      nlinarith
    have hlog2_nn : 0 ≤ 2 * (d : ℝ) * ((d : ℝ) - 1) * Real.log 2 := by
      have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
      positivity
    dsimp [B₀]
    linarith [hlog_le, hsilv, hmul_ht, hlog2_nn]
  have hB₀_le : B₀ ≤ (max B₀ 0 / Rmin) * orderRegulator O := by
    calc B₀ ≤ max B₀ 0 := le_max_left _ _
      _ = (max B₀ 0 / Rmin) * Rmin := (div_mul_cancel₀ _ hRmin_pos.ne').symm
      _ ≤ (max B₀ 0 / Rmin) * orderRegulator O :=
          mul_le_mul_of_nonneg_left hR_ge_Rmin (by positivity)
  have hcomb : Real.log |(O.discr : ℝ)| ≤ (A + max B₀ 0 / Rmin + 1) * orderRegulator O := by
    nlinarith
  dsimp [c]
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity), mul_comm]
  exact hcomb

end OrderRegulator

end Papers.arxiv_2406_01111
