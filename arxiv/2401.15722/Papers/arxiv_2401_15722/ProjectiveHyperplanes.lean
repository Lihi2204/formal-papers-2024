module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anina Gruica, Daniella Bar-Lev, Alberto
   Ravagnani, Eitan Yaakobi, "A Combinatorial Perspective on Random Access Efficiency for DNA
   Storage", arXiv:2401.15722, https://arxiv.org/abs/2401.15722, DOI:
   https://doi.org/10.1109/tit.2025.3623202. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceMobiusExt
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Projectivization.Cardinality

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projective Hyperplane Intersections and Subspace Cardinality Helpers

Auxiliary combinatorial identities on `Projectivization F (Fin k → F)` and subspace-lattice
Möbius inversion used in the recovery-set analyses of `q`-ary projective Hamming and simplex
codes (Section `\ref{sec:rec_bal}`, `L1199–1307`) of Gruica, Bar-Lev, Ravagnani, and Yaakobi
(`arXiv:2401.15722`).

## Main declarations

- `gammaHamm`, `gammaHamm_def`: alternating combinatorial sum `\gamma(s, v)` for projective
  Hamming minimal-recovery-set unions (`\ref{prop:betahamm}`).
- `finsum_Ici_submodule_eq`, `finsum_Iic_submodule_eq`, `card_filter_and_eq_sum_eq`: finite-sum
  bridges between `finsum` over lattice intervals and fiberwise `Finset` counts.
- `card_proj_eq_geom_sum`, `geom_sum_Ico_eq_div`, `card_proj_mem_submodule`,
  `card_proj_notMem_submodule`: projective-point cardinality counts inside and outside a subspace.
- `card_hyperplane_inf_eq_gammaHamm`, `sum_gammaHamm_of_finset_filter`: hyperplane intersection
  counts via upper Möbius inversion.

## Formalization Notes

None (supporting definitions and identities; see `RecoveryBalancedHamming.lean` and
`README.md#formalization-notes` for Proposition `\ref{prop:betahamm}`).
-/

public section

namespace Papers.arxiv_2401_15722

section ProjectiveHyperplanes

/-- Auxiliary combinatorial alternating sum `\gamma(s, v)` appearing in the minimal-recovery-set
union counts of `q`-ary projective Hamming codes (`\ref{prop:betahamm}`). -/
def gammaHamm (q k s v : ℕ) : ℤ :=
  qBinom (q : ℤ) (k - 1) v *
    ∑ u ∈ Finset.Ico v k,
      (q : ℤ) ^ u * qBinom (q : ℤ) (k - v - 1) (u - v) *
        ((q ^ (k - u - 1)).choose s : ℤ) * (-1 : ℤ) ^ (u - v) * (q : ℤ) ^ ((u - v).choose 2)

/-- Definitional expansion of `gammaHamm`. -/
theorem gammaHamm_def (q k s v : ℕ) :
    gammaHamm q k s v =
      qBinom (q : ℤ) (k - 1) v *
        ∑ u ∈ Finset.Ico v k,
          (q : ℤ) ^ u * qBinom (q : ℤ) (k - v - 1) (u - v) *
            ((q ^ (k - u - 1)).choose s : ℤ) * (-1 : ℤ) ^ (u - v) *
            (q : ℤ) ^ ((u - v).choose 2) := by
  rw [gammaHamm]

/-- Express a `finsum` supported on `Set.Ici U` in `Submodule F V` as a `Finset.univ` filter
sum. -/
theorem finsum_Ici_submodule_eq {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [Fintype V] (U : Submodule F V) (h : Submodule F V → ℤ)
    [DecidablePred fun W : Submodule F V ↦ U ≤ W] :
    (∑ᶠ W : Submodule F V, (Set.Ici U).indicator h W) =
      ∑ W ∈ (Finset.univ : Finset (Submodule F V)) with U ≤ W, h W := by
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ)
    (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)), Finset.sum_filter]
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  rw [Set.indicator_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Set.mem_Ici.mp h1) h2
  · exact absurd (Set.mem_Ici.mpr h2) h1
  · rfl

/-- Express a `finsum` supported on `Set.Iic W` in `Submodule F V` as a `Finset.univ` filter
sum. -/
theorem finsum_Iic_submodule_eq {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [Fintype V] (W : Submodule F V) (h : Submodule F V → ℤ)
    [DecidablePred fun U : Submodule F V ↦ U ≤ W] :
    (∑ᶠ U : Submodule F V, (Set.Iic W).indicator h U) =
      ∑ U ∈ (Finset.univ : Finset (Submodule F V)) with U ≤ W, h U := by
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ)
    (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)), Finset.sum_filter]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [Set.indicator_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Set.mem_Iic.mp h1) h2
  · exact absurd (Set.mem_Iic.mpr h2) h1
  · rfl

/-- Fiberwise decomposition of a filtered `Finset.univ` cardinality along `φ : α → β`. -/
theorem card_filter_and_eq_sum_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (P : α → Prop) [DecidablePred P] (φ : α → β) (R : β → Prop)
    [DecidablePred R] :
    ((Finset.univ : Finset α).filter fun x ↦ P x ∧ R (φ x)).card =
      ∑ w ∈ (Finset.univ : Finset β) with R w,
        ((Finset.univ : Finset α).filter fun x ↦ P x ∧ φ x = w).card := by
  rw [Finset.card_eq_sum_card_fiberwise
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.2⟩)]
  refine Finset.sum_congr rfl fun w hw ↦ congrArg Finset.card (Finset.ext fun x ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  exact ⟨fun ⟨⟨hp, _⟩, heq⟩ ↦ ⟨hp, heq⟩, fun ⟨hp, heq⟩ ↦ ⟨⟨hp, heq ▸ hw⟩, heq⟩⟩

/-- Cardinality of `Projectivization F V` as the geometric sum `∑_{i < finrank F V} q^i`. -/
theorem card_proj_eq_geom_sum {F V : Type*} [Field F] [Fintype F] [AddCommGroup V]
    [Module F V] :
    Nat.card (Projectivization F V) =
      ∑ i ∈ Finset.range (Module.finrank F V), Fintype.card F ^ i := by
  rw [Projectivization.card_of_finrank F V rfl, Nat.card_eq_fintype_card]

/-- Truncated geometric sum formula `(q^k - q^v) / (q - 1) = ∑_{i ∈ [v, k)} q^i`. -/
theorem geom_sum_Ico_eq_div {q v k : ℕ} (hq : 2 ≤ q) (hvk : v ≤ k) :
    (q ^ k - q ^ v) / (q - 1) = ∑ i ∈ Finset.Ico v k, q ^ i := by
  have hmul : (∑ i ∈ Finset.Ico v k, q ^ i) * (q - 1) = q ^ k - q ^ v := by
    have hz : ((∑ i ∈ Finset.Ico v k, (q : ℤ) ^ i) * ((q : ℤ) - 1)) =
        (q : ℤ) ^ k - (q : ℤ) ^ v := by
      have h1 := geom_sum_mul (q : ℤ) k
      have h2 := geom_sum_mul (q : ℤ) v
      rw [Finset.sum_Ico_eq_sub _ hvk, sub_mul, h1, h2]; ring
    have hle : q ^ v ≤ q ^ k := Nat.pow_le_pow_right (by omega) hvk
    have hq1 : 1 ≤ q := by omega
    zify [hq1, hle]; exact hz
  rw [← hmul, Nat.mul_div_cancel _ (by omega)]

/-- Number of projective points of `V` whose representative lies in a subspace `U`. -/
theorem card_proj_mem_submodule {F V : Type*} [Field F] [Fintype F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (U : Submodule F V) :
    Nat.card {r : Projectivization F V // r.rep ∈ U} =
      (Fintype.card F ^ Module.finrank F U - 1) / (Fintype.card F - 1) := by
  have : Finite V := Module.finite_of_finite F
  let ιU := Projectivization.map U.subtype U.subtype_injective
  have hιU : Function.Injective ιU := Projectivization.map_injective U.subtype U.subtype_injective
  have hrange : Set.range ιU = {r : Projectivization F V | r.rep ∈ U} := by
    ext r; constructor
    · rintro ⟨q, rfl⟩
      induction q using Projectivization.ind with | h w hw =>
      have hι : ιU (Projectivization.mk F w hw) =
          Projectivization.mk F (U.subtype w) (by simpa using hw) :=
        Projectivization.map_mk _ _ _ _
      obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F (U.subtype w) (by simpa using hw)
      have hrep : (ιU (Projectivization.mk F w hw)).rep = (a : F) • w.1 := by
        rw [hι]; simpa [Units.smul_def] using ha.symm
      change (ιU (Projectivization.mk F w hw)).rep ∈ U
      rw [hrep]; exact U.smul_mem a w.2
    · intro hr
      exact ⟨Projectivization.mk F ⟨r.rep, hr⟩ (by simpa [Subtype.ext_iff] using r.rep_ne_zero),
        by simp [ιU, Projectivization.map_mk]⟩
  have hnc : Nat.card {r : Projectivization F V // r.rep ∈ U} =
      Nat.card (Projectivization F U) := by
    rw [← Set.ncard_ofPred, ← hrange, Set.ncard_range_of_injective hιU]
  rw [hnc, Projectivization.card'' F U, Module.natCard_eq_pow_finrank (K := F),
    Nat.card_eq_fintype_card]

/-- Number of projective points of `V` whose representative lies outside a subspace `U`. -/
theorem card_proj_notMem_submodule {F V : Type*} [Field F] [Fintype F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (U : Submodule F V) :
    Nat.card {r : Projectivization F V // r.rep ∉ U} =
      (Fintype.card F ^ Module.finrank F V - Fintype.card F ^ Module.finrank F U) /
        (Fintype.card F - 1) := by
  have : Finite V := Module.finite_of_finite F
  let _ : Fintype (Projectivization F V) := Fintype.ofFinite _
  classical
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Projectivization F V))) (fun r ↦ r.rep ∈ U)
  rw [Finset.card_univ, Fintype.card_eq_nat_card, card_proj_eq_geom_sum] at hpart
  have hm : (Finset.univ.filter fun r : Projectivization F V ↦ r.rep ∈ U).card =
      ∑ i ∈ Finset.range (Module.finrank F U), Fintype.card F ^ i := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, card_proj_mem_submodule,
      ← Nat.card_eq_fintype_card, ← Module.natCard_eq_pow_finrank (K := F),
      ← Projectivization.card'' F U, card_proj_eq_geom_sum, Nat.card_eq_fintype_card]
  have hnot : (Finset.univ.filter fun r : Projectivization F V ↦ r.rep ∉ U).card =
      Nat.card {r : Projectivization F V // r.rep ∉ U} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hle : Module.finrank F U ≤ Module.finrank F V := by
    simpa only [finrank_top] using Submodule.finrank_mono (le_top : U ≤ ⊤)
  have hadd := Finset.sum_range_add_sum_Ico (fun i ↦ Fintype.card F ^ i) hle
  rw [hm, hnot] at hpart
  rw [geom_sum_Ico_eq_div Fintype.one_lt_card hle]
  omega

private lemma card_interval_notMem {F : Type*} [Field F] [Fintype F] {k : ℕ}
    (p : Projectivization F (Fin k → F)) {W : Submodule F (Fin k → F)} (hpW : p.rep ∉ W)
    {u : ℕ} (hvu : Module.finrank F W ≤ u) (huk : u < k)
    [DecidablePred fun U : Submodule F (Fin k → F) ↦
      W ≤ U ∧ p.rep ∉ U ∧ Module.finrank F U = u] :
    ((Finset.univ.filter fun U : Submodule F (Fin k → F) ↦
        W ≤ U ∧ p.rep ∉ U ∧ Module.finrank F U = u).card : ℤ) =
      (Fintype.card F : ℤ) ^ (u - Module.finrank F W) *
        qBinom (Fintype.card F : ℤ) (k - Module.finrank F W - 1) (u - Module.finrank F W) := by
  classical
  let V := Fin k → F
  rw [Finset.filter_congr_decidable]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Submodule F V)).filter
      fun U ↦ W ≤ U ∧ Module.finrank F U = u)
    (fun U ↦ p.rep ∉ U)
  rw [Finset.filter_filter, Finset.filter_filter] at hpart
  have hf1 : ((Finset.univ : Finset (Submodule F V)).filter fun U ↦
        (W ≤ U ∧ Module.finrank F U = u) ∧ p.rep ∉ U) =
      (Finset.univ : Finset (Submodule F V)).filter fun U ↦
        W ≤ U ∧ p.rep ∉ U ∧ Module.finrank F U = u := by ext U; simp; tauto
  have hf2 : ((Finset.univ : Finset (Submodule F V)).filter fun U ↦
        (W ≤ U ∧ Module.finrank F U = u) ∧ ¬ p.rep ∉ U) =
      (Finset.univ : Finset (Submodule F V)).filter fun U ↦
        W ≤ U ∧ p.rep ∈ U ∧ Module.finrank F U = u := by ext U; simp; tauto
  have hAll_eq : ((Finset.univ : Finset (Submodule F V)).filter fun U ↦
        W ≤ U ∧ Module.finrank F U = u) =
      (Finset.univ : Finset (Submodule F V)).filter fun U ↦
        W ≤ U ∧ U ≤ ⊤ ∧ Module.finrank F U = Module.finrank F W + (u - Module.finrank F W) := by
    ext U; simp only [Finset.mem_filter, Finset.mem_univ, true_and, le_top]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  have hAll : ((Finset.univ : Finset (Submodule F V)).filter fun U ↦
        W ≤ U ∧ Module.finrank F U = u).card =
      qBinom (Fintype.card F) (k - Module.finrank F W) (u - Module.finrank F W) := by
    rw [hAll_eq, Submodule.card_le_and_le_and_finrank_eq le_top (u - Module.finrank F W),
      finrank_top, Module.finrank_fin_fun]
  have hWp_dim : Module.finrank F ↥(W ⊔ F ∙ p.rep) = Module.finrank F W + 1 :=
    Submodule.finrank_sup_span_singleton hpW
  rw [hf1, hf2, hAll] at hpart
  rcases Nat.eq_or_lt_of_le hvu with rfl | hv_lt
  · have hIn0 : ((Finset.univ : Finset (Submodule F V)).filter fun U ↦
        W ≤ U ∧ p.rep ∈ U ∧ Module.finrank F U = Module.finrank F W).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro U _ ⟨hWU, hpU, hUdim⟩
      exact hpW ((Submodule.eq_of_le_of_finrank_eq hWU hUdim.symm) ▸ hpU)
    rw [hIn0, add_zero, Nat.sub_self, qBinom_zero_right] at hpart
    rw [hpart, Nat.sub_self, pow_zero, qBinom_zero_right, mul_one, Nat.cast_one]
  · have hIn_eq : ((Finset.univ : Finset (Submodule F V)).filter fun U ↦
          W ≤ U ∧ p.rep ∈ U ∧ Module.finrank F U = u) =
        (Finset.univ : Finset (Submodule F V)).filter fun U ↦
          W ⊔ F ∙ p.rep ≤ U ∧ U ≤ ⊤ ∧
            Module.finrank F U =
              Module.finrank F ↥(W ⊔ F ∙ p.rep) + (u - Module.finrank F W - 1) := by
      ext U
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, le_top, sup_le_iff,
        Submodule.span_singleton_le_iff_mem, hWp_dim]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, by omega⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, by omega⟩
    have hIn : ((Finset.univ : Finset (Submodule F V)).filter fun U ↦
          W ≤ U ∧ p.rep ∈ U ∧ Module.finrank F U = u).card =
        qBinom (Fintype.card F) (k - Module.finrank F W - 1) (u - Module.finrank F W - 1) := by
      rw [hIn_eq,
        Submodule.card_le_and_le_and_finrank_eq le_top (u - Module.finrank F W - 1),
        finrank_top, Module.finrank_fin_fun, hWp_dim,
        show k - (Module.finrank F W + 1) = k - Module.finrank F W - 1 by omega]
    rw [hIn] at hpart
    have hrec := qBinom_succ_succ (Fintype.card F)
      (k - Module.finrank F W - 1) (u - Module.finrank F W - 1)
    rw [show k - Module.finrank F W - 1 + 1 = k - Module.finrank F W by omega,
      show u - Module.finrank F W - 1 + 1 = u - Module.finrank F W by omega] at hrec
    have hnat : ((Finset.univ : Finset (Submodule F V)).filter fun U ↦
          W ≤ U ∧ p.rep ∉ U ∧ Module.finrank F U = u).card =
        Fintype.card F ^ (u - Module.finrank F W) *
          qBinom (Fintype.card F) (k - Module.finrank F W - 1) (u - Module.finrank F W) := by
      omega
    rw [hnat, Nat.cast_mul, Nat.cast_pow]
    congr 1
    simpa using RingHom.map_qBinom (Nat.castRingHom ℤ) (Fintype.card F)
      (k - Module.finrank F W - 1) (u - Module.finrank F W)

private lemma count_hyperplanes_containing_notMem {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (p : Projectivization F (Fin k → F))
    (U : Submodule F (Fin k → F)) (hpU : p.rep ∉ U)
    [DecidablePred fun H : Submodule F (Fin k → F) ↦
      U ≤ H ∧ p.rep ∉ H ∧ Module.finrank F H = k - 1] :
    ((Finset.univ : Finset (Submodule F (Fin k → F))).filter fun H ↦
        U ≤ H ∧ p.rep ∉ H ∧ Module.finrank F H = k - 1).card =
      Fintype.card F ^ (k - Module.finrank F U - 1) := by
  classical
  rw [Finset.filter_congr_decidable]
  have hUk : Module.finrank F U < k := by
    have hle : Module.finrank F U ≤ k := by simpa using Submodule.finrank_le U
    refine lt_of_le_of_ne hle fun heq ↦ hpU ?_
    have htop : U = (⊤ : Submodule F (Fin k → F)) :=
      Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact heq)
    exact htop ▸ Submodule.mem_top
  have hz := card_interval_notMem p hpU (by omega : Module.finrank F U ≤ k - 1) (by omega)
  have hqb : qBinom (Fintype.card F : ℤ) (k - Module.finrank F U - 1)
      (k - 1 - Module.finrank F U) = 1 := by
    rw [show k - 1 - Module.finrank F U = k - Module.finrank F U - 1 by omega,
      ← qBinom_symm _ le_rfl, Nat.sub_self, qBinom_zero_right]
  rw [hqb, mul_one, show k - 1 - Module.finrank F U = k - Module.finrank F U - 1 by omega] at hz
  exact Nat.cast_injective (R := ℤ) (by simpa [Nat.cast_pow] using hz)

private lemma card_subspace_notMem_finrank {F : Type*} [Field F] [Fintype F] {k : ℕ}
    (p : Projectivization F (Fin k → F)) {v : ℕ} (hvk : v < k)
    [DecidablePred fun W : Submodule F (Fin k → F) ↦ p.rep ∉ W ∧ Module.finrank F W = v] :
    ((Finset.univ : Finset (Submodule F (Fin k → F))).filter fun W : Submodule F (Fin k → F) ↦
        p.rep ∉ W ∧ Module.finrank F W = v).card =
      Fintype.card F ^ v * qBinom (Fintype.card F) (k - 1) v := by
  classical
  rw [Finset.filter_congr_decidable]
  have heq :
      ((Finset.univ : Finset (Submodule F (Fin k → F))).filter fun W : Submodule F (Fin k → F) ↦
          p.rep ∉ W ∧ Module.finrank F W = v) =
        (Finset.univ : Finset (Submodule F (Fin k → F))).filter fun W : Submodule F (Fin k → F) ↦
          (⊥ : Submodule F (Fin k → F)) ≤ W ∧ p.rep ∉ W ∧ Module.finrank F W = v := by
    ext W; simp
  have hz := card_interval_notMem p (W := ⊥) (by simp [p.rep_ne_zero]) (by simp) hvk
  simp only [finrank_bot, Nat.sub_zero] at hz
  have hz' : (((Finset.univ : Finset (Submodule F (Fin k → F))).filter
        fun W : Submodule F (Fin k → F) ↦ p.rep ∉ W ∧ Module.finrank F W = v).card : ℤ) =
      ((Fintype.card F ^ v * qBinom (Fintype.card F) (k - 1) v : ℕ) : ℤ) := by
    rw [heq, hz, Nat.cast_mul, Nat.cast_pow]
    congr 1
    simpa using (RingHom.map_qBinom (Nat.castRingHom ℤ) (Fintype.card F) (k - 1) v).symm
  exact Nat.cast_injective (R := ℤ) hz'

/-- Number of `m`-sets of hyperplanes avoiding `p.rep` whose intersection has dimension `v`
equals `gammaHamm q k m v`. -/
theorem card_hyperplane_inf_eq_gammaHamm {F : Type*} [Field F] [Fintype F] {k : ℕ}
    (p : Projectivization F (Fin k → F)) {m : ℕ} (hm : 1 ≤ m)
    {v : ℕ} (hvk : v < k) :
    (Nat.card {ℋ : Finset {H : Submodule F (Fin k → F) //
        Module.finrank F H = k - 1 ∧ p.rep ∉ H} //
        ℋ.card = m ∧
          Module.finrank F
            (ℋ.inf (fun H ↦ (H.1 : Submodule F (Fin k → F))) : Submodule F (Fin k → F)) = v} :
        ℤ) =
      gammaHamm (Fintype.card F) k m v := by
  classical
  let V := Fin k → F
  let q := Fintype.card F
  let HSet := {H : Submodule F V // Module.finrank F H = k - 1 ∧ p.rep ∉ H}
  let _ : Fintype HSet := Fintype.ofFinite _
  let infH : Finset HSet → Submodule F V := fun ℋ ↦ ℋ.inf fun H ↦ (H.1 : Submodule F V)
  let f : Submodule F V → ℤ := fun W ↦
    (((Finset.univ : Finset (Finset HSet)).filter fun ℋ ↦ ℋ.card = m ∧ infH ℋ = W).card : ℤ)
  let g : Submodule F V → ℤ := fun U ↦
    (((Finset.univ : Finset (Finset HSet)).filter fun ℋ ↦ ℋ.card = m ∧ U ≤ infH ℋ).card : ℤ)
  have hfg : ∀ U : Submodule F V,
      g U = ∑ᶠ W : Submodule F V, (Set.Ici U).indicator f W := fun U ↦ by
    dsimp only [g, f]
    rw [finsum_Ici_submodule_eq]
    exact_mod_cast card_filter_and_eq_sum_eq (fun ℋ : Finset HSet ↦ ℋ.card = m) infH (U ≤ ·)
  have hg_val : ∀ U : Submodule F V,
      g U = if p.rep ∈ U then 0 else ((q ^ (k - Module.finrank F U - 1)).choose m : ℤ) := by
    intro U
    by_cases hpU : p.rep ∈ U
    · simp only [hpU, ↓reduceIte]
      have hemp : ((Finset.univ : Finset (Finset HSet)).filter
          fun ℋ ↦ ℋ.card = m ∧ U ≤ infH ℋ) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro ℋ _ ⟨hm', hU⟩
        obtain ⟨H, hH⟩ := Finset.card_pos.mp (by omega : 0 < ℋ.card)
        exact H.2.2 ((hU.trans (Finset.inf_le hH)) hpU)
      dsimp only [g]; rw [hemp, Finset.card_empty, Nat.cast_zero]
    · simp only [hpU, ↓reduceIte]
      let A : Finset HSet := Finset.univ.filter fun H : HSet ↦ U ≤ H.1
      have hfilt : ((Finset.univ : Finset (Finset HSet)).filter
            fun ℋ ↦ ℋ.card = m ∧ U ≤ infH ℋ) = A.powersetCard m := by
        ext ℋ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
          Finset.subset_iff, A, infH, Finset.le_inf_iff]; tauto
      have hA_card : A.card = q ^ (k - Module.finrank F U - 1) := by
        rw [← count_hyperplanes_containing_notMem p U hpU]
        refine Finset.card_bij (fun H _ ↦ H.1)
          (fun H hH ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hH).2, H.2.2, H.2.1⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h) ?_
        intro H hH; obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hH).2
        exact ⟨⟨H, h3, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
      dsimp only [g]; rw [hfilt, Finset.card_powersetCard, hA_card]
  have hinv := (Submodule.moebius_upper_inversion_iff f g).mp hfg
  have hW_val : ∀ W : Submodule F V, p.rep ∉ W → Module.finrank F W = v →
      f W = ∑ u ∈ Finset.Ico v k,
        (q : ℤ) ^ (u - v) * qBinom (q : ℤ) (k - v - 1) (u - v) *
          ((q ^ (k - u - 1)).choose m : ℤ) * (-1 : ℤ) ^ (u - v) *
          (q : ℤ) ^ ((u - v).choose 2) := by
    intro W hpW hWv
    have hfW := hinv W
    rw [finsum_Ici_submodule_eq] at hfW
    have hrestrict :
        (∑ U ∈ (Finset.univ : Finset (Submodule F V)).filter (fun U : Submodule F V ↦ W ≤ U),
            Submodule.mobiusCoeff F W U • g U) =
          ∑ U ∈ (Finset.univ : Finset (Submodule F V)).filter
              (fun U : Submodule F V ↦ W ≤ U ∧ p.rep ∉ U),
            Submodule.mobiusCoeff F W U * ((q ^ (k - Module.finrank F U - 1)).choose m : ℤ) := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun U _ ↦ ?_
      rw [smul_eq_mul, hg_val U]; split_ifs <;> simp_all
    have hmaps : Set.MapsTo (fun U : Submodule F V ↦ Module.finrank F U)
        ((Finset.univ : Finset (Submodule F V)).filter
          fun U : Submodule F V ↦ W ≤ U ∧ p.rep ∉ U)
        (Finset.Ico v k) := by
      intro U hU
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hU ⊢
      have h1 : v ≤ Module.finrank F U := hWv ▸ Submodule.finrank_mono hU.1
      have h2 : Module.finrank F U < k := by
        have hle : Module.finrank F U ≤ k := by
          simpa [V, Module.finrank_fin_fun] using Submodule.finrank_le U
        refine lt_of_le_of_ne hle fun heq ↦ hU.2 ?_
        have htop : U = (⊤ : Submodule F (Fin k → F)) :=
          Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact heq)
        exact htop ▸ Submodule.mem_top
      exact Finset.mem_Ico.mpr ⟨h1, h2⟩
    rw [hfW]
    change (∑ U ∈ (Finset.univ : Finset (Submodule F V)).filter
        (fun U : Submodule F V ↦ W ≤ U), Submodule.mobiusCoeff F W U • g U) = _
    rw [hrestrict, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [Finset.mem_Ico] at hu
    have hfilt_eq :
        (((Finset.univ : Finset (Submodule F V)).filter
            fun U : Submodule F V ↦ W ≤ U ∧ p.rep ∉ U).filter
          fun U : Submodule F V ↦ Module.finrank F U = u) =
          (Finset.univ : Finset (Submodule F V)).filter fun U : Submodule F V ↦
            W ≤ U ∧ p.rep ∉ U ∧ Module.finrank F U = u := by
      ext U; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    rw [hfilt_eq]
    have hcon :
        (∑ U ∈ (Finset.univ : Finset (Submodule F V)).filter
              (fun U : Submodule F V ↦ W ≤ U ∧ p.rep ∉ U ∧ Module.finrank F U = u),
            Submodule.mobiusCoeff F W U * ((q ^ (k - Module.finrank F U - 1)).choose m : ℤ)) =
          ∑ _U ∈ (Finset.univ : Finset (Submodule F V)).filter
              (fun U : Submodule F V ↦ W ≤ U ∧ p.rep ∉ U ∧ Module.finrank F U = u),
            (((q ^ (k - u - 1)).choose m : ℤ) * (-1 : ℤ) ^ (u - v) *
              (q : ℤ) ^ ((u - v).choose 2)) := by
      refine Finset.sum_congr rfl fun U hU ↦ ?_
      obtain ⟨hWU, _, hUu⟩ := (Finset.mem_filter.mp hU).2
      rw [Submodule.mobiusCoeff_of_le hWU, hUu, hWv]; ring
    rw [hcon, Finset.sum_const, nsmul_eq_mul]
    have hcnt := card_interval_notMem p hpW (hWv.symm ▸ hu.1) hu.2
    rw [hWv] at hcnt
    rw [hcnt]; ring
  have hmaps_all : Set.MapsTo infH
      ((Finset.univ : Finset (Finset HSet)).filter fun ℋ ↦
        ℋ.card = m ∧ Module.finrank F (infH ℋ) = v)
      ((Finset.univ : Finset (Submodule F V)).filter fun W : Submodule F V ↦
        p.rep ∉ W ∧ Module.finrank F W = v) := by
    intro ℋ hℋ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hℋ ⊢
    obtain ⟨H, hH⟩ := Finset.card_pos.mp (by omega : 0 < ℋ.card)
    exact ⟨fun hp ↦ H.2.2 ((Finset.inf_le hH : infH ℋ ≤ H.1) hp), hℋ.2⟩
  have hcard_all :
      ((Finset.univ : Finset (Finset HSet)).filter fun ℋ ↦
          ℋ.card = m ∧ Module.finrank F (infH ℋ) = v).card =
        ∑ W ∈ (Finset.univ : Finset (Submodule F V)).filter
            (fun W : Submodule F V ↦ p.rep ∉ W ∧ Module.finrank F W = v),
          ((Finset.univ : Finset (Finset HSet)).filter fun ℋ ↦
            ℋ.card = m ∧ infH ℋ = W).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps_all]
    refine Finset.sum_congr rfl fun W hW ↦ congrArg Finset.card (Finset.ext fun ℋ ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW ⊢
    exact ⟨fun ⟨⟨hc, _⟩, heq⟩ ↦ ⟨hc, heq⟩, fun ⟨hc, heq⟩ ↦ ⟨⟨hc, heq ▸ hW.2⟩, heq⟩⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hcard_all, Nat.cast_sum]
  have hsum_W :
      (∑ W ∈ (Finset.univ : Finset (Submodule F V)).filter
          (fun W : Submodule F V ↦ p.rep ∉ W ∧ Module.finrank F W = v),
          f W) =
        ∑ _W ∈ (Finset.univ : Finset (Submodule F V)).filter
            (fun W : Submodule F V ↦ p.rep ∉ W ∧ Module.finrank F W = v),
          ∑ u ∈ Finset.Ico v k,
            (q : ℤ) ^ (u - v) * qBinom (q : ℤ) (k - v - 1) (u - v) *
              ((q ^ (k - u - 1)).choose m : ℤ) * (-1 : ℤ) ^ (u - v) *
              (q : ℤ) ^ ((u - v).choose 2) :=
    Finset.sum_congr rfl fun W hW ↦
      let ⟨hpW, hWv⟩ := (Finset.mem_filter.mp hW).2; hW_val W hpW hWv
  change (∑ W ∈ (Finset.univ : Finset (Submodule F V)).filter
      (fun W : Submodule F V ↦ p.rep ∉ W ∧ Module.finrank F W = v), f W) = _
  rw [hsum_W, Finset.sum_const, nsmul_eq_mul, card_subspace_notMem_finrank p hvk, Nat.cast_mul,
    Nat.cast_pow, show ((qBinom (Fintype.card F) (k - 1) v : ℕ) : ℤ) =
      qBinom (Fintype.card F : ℤ) (k - 1) v by
        simpa using RingHom.map_qBinom (Nat.castRingHom ℤ) (Fintype.card F) (k - 1) v]
  dsimp only [q]
  rw [gammaHamm_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [Finset.mem_Ico] at hu
  have hexp : (Fintype.card F : ℤ) ^ v * (Fintype.card F : ℤ) ^ (u - v) =
      (Fintype.card F : ℤ) ^ u := by
    rw [← pow_add, Nat.add_sub_of_le hu.1]
  calc (Fintype.card F : ℤ) ^ v * qBinom (Fintype.card F : ℤ) (k - 1) v *
        ((Fintype.card F : ℤ) ^ (u - v) *
          qBinom (Fintype.card F : ℤ) (k - v - 1) (u - v) *
          (((Fintype.card F) ^ (k - u - 1)).choose m : ℤ) * (-1 : ℤ) ^ (u - v) *
          (Fintype.card F : ℤ) ^ ((u - v).choose 2))
      = ((Fintype.card F : ℤ) ^ v * (Fintype.card F : ℤ) ^ (u - v)) *
          qBinom (Fintype.card F : ℤ) (k - 1) v *
          qBinom (Fintype.card F : ℤ) (k - v - 1) (u - v) *
          (((Fintype.card F) ^ (k - u - 1)).choose m : ℤ) * (-1 : ℤ) ^ (u - v) *
          (Fintype.card F : ℤ) ^ ((u - v).choose 2) := by ring
    _ = (Fintype.card F : ℤ) ^ u *
          qBinom (Fintype.card F : ℤ) (k - 1) v *
          qBinom (Fintype.card F : ℤ) (k - v - 1) (u - v) *
          (((Fintype.card F) ^ (k - u - 1)).choose m : ℤ) * (-1 : ℤ) ^ (u - v) *
          (Fintype.card F : ℤ) ^ ((u - v).choose 2) := by rw [hexp]
    _ = _ := by ring

/-- Aggregate count of `m`-sets of hyperplanes avoiding `p.rep` whose intersection dimension
satisfies a predicate `gdim : ℕ → Prop`. -/
theorem sum_gammaHamm_of_finset_filter {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (p : Projectivization F (Fin k → F))
    {m : ℕ} (hm : 1 ≤ m) (gdim : ℕ → Prop) [DecidablePred gdim]
    [Fintype {H : Submodule F (Fin k → F) // Module.finrank F H = k - 1 ∧ p.rep ∉ H}] :
    ((Finset.univ.filter fun ℋ : Finset {H : Submodule F (Fin k → F) //
          Module.finrank F H = k - 1 ∧ p.rep ∉ H} ↦
        ℋ.card = m ∧
          gdim (Module.finrank F
            (ℋ.inf (fun H ↦ (H.1 : Submodule F (Fin k → F))) :
              Submodule F (Fin k → F)))).card : ℤ) =
      ∑ v ∈ Finset.range k, if gdim v then gammaHamm (Fintype.card F) k m v else 0 := by
  classical
  let V := Fin k → F
  let HSet := {H : Submodule F V // Module.finrank F H = k - 1 ∧ p.rep ∉ H}
  let infH : Finset HSet → Submodule F V := fun ℋ ↦ ℋ.inf fun H ↦ (H.1 : Submodule F V)
  let S := Finset.univ.filter fun ℋ : Finset HSet ↦
    ℋ.card = m ∧ gdim (Module.finrank F (infH ℋ))
  have hmaps : Set.MapsTo (fun ℋ : Finset HSet ↦ Module.finrank F (infH ℋ)) S (Finset.range k) := by
    intro ℋ hℋ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S] at hℋ ⊢
    obtain ⟨H, hH⟩ := Finset.card_pos.mp (by omega : 0 < ℋ.card)
    have hpW : p.rep ∉ infH ℋ := fun hp ↦ H.2.2 ((Finset.inf_le hH : infH ℋ ≤ H.1) hp)
    have hle : Module.finrank F (infH ℋ) ≤ k := by
      simpa [V, Module.finrank_fin_fun] using Submodule.finrank_le (infH ℋ)
    exact Finset.mem_range.mpr (lt_of_le_of_ne hle fun heq ↦ hpW <| by
      have htop : infH ℋ = (⊤ : Submodule F (Fin k → F)) :=
        Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact heq)
      exact htop ▸ Submodule.mem_top)
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [Finset.mem_range] at hv
  by_cases hgv : gdim v
  · simp only [hgv, ↓reduceIte]
    have hfeq : S.filter (fun ℋ : Finset HSet ↦ Module.finrank F (infH ℋ) = v) =
        Finset.univ.filter fun ℋ : Finset HSet ↦ ℋ.card = m ∧ Module.finrank F (infH ℋ) = v := by
      ext ℋ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
      exact ⟨fun ⟨⟨hc, _⟩, hd⟩ ↦ ⟨hc, hd⟩, fun ⟨hc, hd⟩ ↦ ⟨⟨hc, hd.symm ▸ hgv⟩, hd⟩⟩
    rw [hfeq, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact card_hyperplane_inf_eq_gammaHamm p hm hv
  · simp only [hgv, ↓reduceIte]
    have hfeq : S.filter (fun ℋ : Finset HSet ↦ Module.finrank F (infH ℋ) = v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro ℋ hℋ hd
      exact hgv (hd ▸ (Finset.mem_filter.mp hℋ).2.2)
    rw [hfeq, Finset.card_empty, Nat.cast_zero]

end ProjectiveHyperplanes

end Papers.arxiv_2401_15722
