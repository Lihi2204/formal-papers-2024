module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Lotter, Rosa Preiß, "Cyclic
   polytopes through the lens of iterated integrals", arXiv:2412.11283v1,
   https://arxiv.org/abs/2412.11283v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11283.AbundantInvariantsJacobian
public import Papers.arxiv_2412_11283.ExplicitExamples
public import Papers.arxiv_2412_11283.VolumeStabilizer
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.FiniteType

import PaperLib.RingTheory.Jacobian.AlgebraicIndependenceExt
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# The Ring of Volume Invariants `Inv^d`, `Conj:only vol for d+2`, and Section 5–6 Theorems

Formalization of Sections 5 (`sec:ring_of_invariants`, L495–647) and 6 (Outlook, L657–730) of
Felix Lotter and Rosa Preiß, *Cyclic polytopes through the lens of iterated integrals*
(`arXiv:2412.11283v1`, Le Matematiche 80(1), 2025, 365–385).

## Main declarations

- `invWordsGeq`, `invWordsAll`, `invWordsAll_eq_inf`, `plIdeal_le_of_le`,
  `plIdeal_d_add_two_subset_invWords`, `invWordsAll_inf_plIdeal_eq`, `invWordsAll_directSum_decomp`,
  `signedVolWord_mem_invWordsAll`: definitions and structural decomposition (L497–506).
- `ConjOnlyVolForDPlusTwo`, `conjOnlyVolForDPlusTwo_iff`, `conjOnlyVolForDPlusTwo_zero`,
  `conjOnlyVolForDPlusTwo_one`, `stwOneAlgEquivPolynomial`, `plIdeal_one_eq_bot`: the `n = d + 2`
  volume-only conjecture (`conj:only vol for d+2`, L509–513) and 1D polynomial isomorphism.
- `prop_inv_geq3_odd`, `prop_inv_loopclosure_timerev`: exact descriptions of `invWordsGeq d`
  (`L575–581`, `L621–629`).
- `thm_abundant_invariants`: infinite algebraic independence and non-finite-generation of
  `invWordsGeq d ∩ plIdeal d (d + 2)` and `invWordsAll d` for `2 ≤ d` (`L631–647`).
- `invWordsAll_two_eq_loopClosureInv`, `signedVol3_mul_signedVol3_mem_invWordsAll`,
  `deg6_2d_word_mem_invWordsAll`, `deg7_4d_no_nonzero_comb_mem_invWordsAll`,
  `pathVolEquiv`, `pathVolEquiv_permPts`, `pathVolEquiv_add_const`,
  `pathVolEquiv_remove_convex_comb`, `pathVolEquiv_of_conjOnlyVolForDPlusTwo`,
  `permPolyEquiv_orthogonalReynolds`, `invWordsFull`, `invWords_full_perm_eq_bot`,
  `invWords_cycleRight_eq_loopClosureInv`, `invWords_dihedral_eq`:
  Section 6 Outlook theorems (L657–730).

## Source correspondence

Corresponds to `lotter-preiss.tex` lines 495–730.

## Formalization Notes

`conj:only vol for d+2` fails at `d = 2`, `thm:abundant invariants` requires `2 ≤ d` (`d = 0, 1`
fail), and `Inv^d(S_n)` is `ℝ · 1 = ⊥` rather than `{0}`; see `README.md#formalization-notes`
§§1, 8, 9, `ErrataCounterexamples.lean`, and `LowDimErrata.lean`.
-/

public section

namespace Papers.arxiv_2412_11283

open scoped BigOperators DirectSum
open PathSignature (polygonalSignature pathSignature pathSignatureAlgHom pathSignatureAlgHom_apply
  pathSignatureAlgHom_toShuffle pathSignature_lineMap isPiecewiseC1On_lineMap
  toConv_polygonalSignature_eq_listProd)
open TauCeti (ShuffleTensorWords TensorWords)

private abbrev Pt (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Dual (d : ℕ) := StrongDual ℝ (Pt d)
private abbrev TW (d : ℕ) := TensorWords ℝ (Dual d)
private abbrev STW (d : ℕ) := ShuffleTensorWords ℝ (Dual d)

/-! ### 1. `invWordsGeq`, `invWordsAll`, and `plIdeal` decomposition (`L497–506`) -/

section InvariantRings

/-- The intersection `Inv^d_{≥ d+3} := ⋂_{n ≥ d+3} Inv^d_n(C^d_n)` (L498). -/
noncomputable def invWordsGeq (d : ℕ) :
    Subalgebra ℝ (TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) where
  carrier := {w | ∀ n : ℕ, d + 3 ≤ n → w ∈ invWords d n (posMatStab d n)}
  mul_mem' ha hb n hn := (invWords d n (posMatStab d n)).mul_mem (ha n hn) (hb n hn)
  one_mem' n _ := (invWords d n (posMatStab d n)).one_mem
  add_mem' ha hb n hn := (invWords d n (posMatStab d n)).add_mem (ha n hn) (hb n hn)
  zero_mem' n _ := (invWords d n (posMatStab d n)).zero_mem
  algebraMap_mem' r n _ := (invWords d n (posMatStab d n)).algebraMap_mem r

/-- The ring of volume invariants `Inv^d := ⋂_{n ≥ d+1} Inv^d_n(C^d_n)` (L500). -/
noncomputable def invWordsAll (d : ℕ) :
    Subalgebra ℝ (TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) where
  carrier := {w | ∀ n : ℕ, d + 1 ≤ n → w ∈ invWords d n (posMatStab d n)}
  mul_mem' ha hb n hn := (invWords d n (posMatStab d n)).mul_mem (ha n hn) (hb n hn)
  one_mem' n _ := (invWords d n (posMatStab d n)).one_mem
  add_mem' ha hb n hn := (invWords d n (posMatStab d n)).add_mem (ha n hn) (hb n hn)
  zero_mem' n _ := (invWords d n (posMatStab d n)).zero_mem
  algebraMap_mem' r n _ := (invWords d n (posMatStab d n)).algebraMap_mem r

/-- Membership in `invWordsGeq d` unpacks to invariance in `C^d_n` for all `n ≥ d + 3`. -/
@[simp]
theorem mem_invWordsGeq_iff (d : ℕ)
    (w : TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :
    w ∈ invWordsGeq d ↔ ∀ n : ℕ, d + 3 ≤ n → w ∈ invWords d n (posMatStab d n) := Iff.rfl

/-- Membership in `invWordsAll d` unpacks to invariance in `C^d_n` for all `n ≥ d + 1`. -/
@[simp]
theorem mem_invWordsAll_iff (d : ℕ)
    (w : TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) :
    w ∈ invWordsAll d ↔ ∀ n : ℕ, d + 1 ≤ n → w ∈ invWords d n (posMatStab d n) := Iff.rfl

/-- Decomposition `Inv^d = Inv^d_{d+1} ⊓ Inv^d_{d+2} ⊓ Inv^d_{≥ d+3}` (L500). -/
theorem invWordsAll_eq_inf (d : ℕ) :
    invWordsAll d =
      invWords d (d + 1) (posMatStab d (d + 1)) ⊓
      invWords d (d + 2) (posMatStab d (d + 2)) ⊓
      invWordsGeq d := by
  ext w
  change (w ∈ invWordsAll d) ↔
    (w ∈ invWords d (d + 1) (posMatStab d (d + 1)) ∧
      w ∈ invWords d (d + 2) (posMatStab d (d + 2))) ∧ w ∈ invWordsGeq d
  simp only [mem_invWordsAll_iff, mem_invWordsGeq_iff]
  constructor
  · intro hw
    exact ⟨⟨hw (d + 1) le_rfl, hw (d + 2) (by omega)⟩, fun n hn ↦ hw n (by omega)⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩ n hn
    rcases (by omega : n = d + 1 ∨ n = d + 2 ∨ d + 3 ≤ n) with rfl | rfl | hge
    · exact h1
    · exact h2
    · exact h3 n hge

/-- For `1 ≤ m ≤ n`, every element vanishing on all `n`-point polygonal paths also vanishes on
all `m`-point polygonal paths: `plIdeal d n ≤ plIdeal d m`. -/
theorem plIdeal_le_of_le {d m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    plIdeal d n ≤ plIdeal d m := by
  intro w hw
  rw [mem_plIdeal_iff] at hw ⊢
  rw [← sigPolyHom_rename_clampLeft d hm (Fin.castLEOrderEmb hmn) w, hw, map_zero]

/-- `plIdeal d n` lies inside `invWords d n G` for every subgroup `G ≤ Equiv.Perm (Fin n)`. -/
theorem plIdeal_subset_invWords (d n : ℕ) (G : Subgroup (Equiv.Perm (Fin n))) :
    (plIdeal d n : Set (TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d))))) ⊆
      invWords d n G := by
  intro w hw
  rw [SetLike.mem_coe, mem_plIdeal_iff] at hw
  rw [SetLike.mem_coe, mem_invWords_iff_permPolyEquiv]
  intro σ _
  rw [hw, map_zero]

/-- `I(PL^d_{d+2}) ⊆ Inv^d_{d+1} ∩ Inv^d_{d+2}` (L502). -/
theorem plIdeal_d_add_two_subset_invWords (d : ℕ) :
    (plIdeal d (d + 2) :
        Set (TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d))))) ⊆
      (invWords d (d + 1) (posMatStab d (d + 1)) : Set _) ∩
        (invWords d (d + 2) (posMatStab d (d + 2)) : Set _) := by
  intro w hw
  refine ⟨plIdeal_subset_invWords d (d + 1) (posMatStab d (d + 1)) ?_,
    plIdeal_subset_invWords d (d + 2) (posMatStab d (d + 2)) hw⟩
  exact plIdeal_le_of_le (by omega) (by omega) hw

/-- `Inv^d ∩ I(PL^d_{d+2}) = Inv^d_{≥ d+3} ∩ I(PL^d_{d+2})` (L502–506). -/
theorem invWordsAll_inf_plIdeal_eq (d : ℕ) :
    (invWordsAll d).toSubmodule ⊓ (plIdeal d (d + 2)).restrictScalars ℝ =
      (invWordsGeq d).toSubmodule ⊓ (plIdeal d (d + 2)).restrictScalars ℝ := by
  ext w
  change (w ∈ invWordsAll d ∧ w ∈ plIdeal d (d + 2)) ↔
    (w ∈ invWordsGeq d ∧ w ∈ plIdeal d (d + 2))
  rw [invWordsAll_eq_inf]
  change ((w ∈ _ ∧ w ∈ _) ∧ w ∈ invWordsGeq d) ∧ w ∈ plIdeal d (d + 2) ↔ _
  constructor
  · rintro ⟨⟨_, hgeq⟩, hpl⟩
    exact ⟨hgeq, hpl⟩
  · rintro ⟨hgeq, hpl⟩
    have hsub := plIdeal_d_add_two_subset_invWords d hpl
    exact ⟨⟨hsub, hgeq⟩, hpl⟩

/-- Vector-space direct-sum splitting `Inv^d ≃ (Inv^d / (Inv^d ∩ I(PL^d_{d+2}))) ×
(Inv^d_{≥ d+3} ∩ I(PL^d_{d+2}))` (L504–506). -/
theorem invWordsAll_directSum_decomp (d : ℕ) :
    Nonempty ((invWordsAll d).toSubmodule ≃ₗ[ℝ]
      ((invWordsAll d).toSubmodule ⧸
        (((invWordsAll d).toSubmodule ⊓ (plIdeal d (d + 2)).restrictScalars ℝ).comap
          (invWordsAll d).toSubmodule.subtype)) ×
      ↥((invWordsGeq d).toSubmodule ⊓ (plIdeal d (d + 2)).restrictScalars ℝ)) := by
  classical
  let A : Submodule ℝ (STW d) := (invWordsAll d).toSubmodule
  let K : Submodule ℝ (STW d) := A ⊓ (plIdeal d (d + 2)).restrictScalars ℝ
  let K' : Submodule ℝ A := K.comap A.subtype
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl K'
  let e1 : A ≃ₗ[ℝ] Q × K' := (Submodule.prodEquivOfIsCompl Q K' hQ.symm).symm
  let e2 : (A ⧸ K') ≃ₗ[ℝ] Q := Submodule.quotientEquivOfIsCompl K' Q hQ
  have hmap : K'.map A.subtype = K :=
    Submodule.map_comap_eq_of_le (by rw [Submodule.range_subtype]; exact inf_le_left)
  let e3 : K' ≃ₗ[ℝ] ↥K :=
    (Submodule.equivMapOfInjective A.subtype (Submodule.injective_subtype A) K').trans
      (LinearEquiv.ofEq _ _ hmap)
  let e3' : K' ≃ₗ[ℝ] ↥((invWordsGeq d).toSubmodule ⊓ (plIdeal d (d + 2)).restrictScalars ℝ) :=
    e3.trans (LinearEquiv.ofEq _ _ (invWordsAll_inf_plIdeal_eq d))
  exact ⟨e1.trans (e2.symm.prodCongr e3')⟩

/-- `signedVolWord d ∈ invWordsAll d` for all `1 ≤ d` (L138). -/
theorem signedVolWord_mem_invWordsAll {d : ℕ} (hd : 1 ≤ d) :
    signedVolWord d ∈ invWordsAll d := by
  rw [mem_invWordsAll_iff]
  intro n hn
  exact signedVolWord_mem_posMatStab hd hn

end InvariantRings

/-! ### 2. Conjecture `conj:only vol for d+2` (`L509–513`) and 1D polynomial isomorphism -/

section OnlyVolConjecture

/-- **`conj:only vol for d+2` (L509–513)**: the image of `Inv^d_{d+2}` in `S^d[x₁, ..., x_{d+2}]`
equals the subalgebra generated by `H^d_{d+2}(vol_d)`. (True for `d = 0, 1`; disproved at `d = 2`
in `ErrataCounterexamples.lean`.) -/
noncomputable def ConjOnlyVolForDPlusTwo (d : ℕ) : Prop :=
  (invWords d (d + 2) (posMatStab d (d + 2))).map (sigPolyHom d (d + 2)) =
    Algebra.adjoin ℝ {sigPolyHom d (d + 2) (signedVolWord d)}

private lemma adjoin_singleton_toSubmodule {A : Type*} [CommRing A] [Algebra ℝ A] (x : A) :
    (Algebra.adjoin ℝ {x}).toSubmodule =
      Submodule.span ℝ (Set.range fun k : ℕ ↦ x ^ k) := by
  rw [Algebra.adjoin_eq_span]
  congr 1
  ext y
  simp [Submonoid.mem_closure_singleton, eq_comm]

private lemma pos_plSig_signedVolWord_of_isPositive {d n : ℕ} (hd : 1 ≤ d) (hdn : d + 1 ≤ n)
    {x : Fin n → Pt d}
    (hx : ∀ f : Fin (d + 1) ↪o Fin n, 0 < (Affine.Simplex.borderedVertexMatrix (x ∘ f)).det) :
    0 < plSig (by omega : 1 ≤ n) x (signedVolWord d).ofShuffle := by
  rw [plSig_signedVolWord_eq_volume_of_isPositive hd hdn hx]
  let f0 : Fin (d + 1) ↪o Fin n := Fin.castLEOrderEmb hdn
  let s : Affine.Simplex ℝ (Pt d) d :=
    ⟨x ∘ f0, (Affine.Simplex.det_borderedVertexMatrix_ne_zero_iff _).mp (hx f0).ne'⟩
  have hvol_pos : 0 < MeasureTheory.volume.real s.closedSimplex := by
    rw [Affine.Simplex.volume_real_closedSimplex_eq_volume,
      Affine.Simplex.volume_eq_factorial_inv_abs_det_bordered, abs_of_pos (hx f0)]
    exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos d))) (hx f0)
  have hsub : s.closedSimplex ⊆ convexHull ℝ (Set.range x) := by
    rw [s.closedSimplex_def]; exact convexHull_mono (Set.range_comp_subset_range f0 x)
  have hfin : MeasureTheory.volume (convexHull ℝ (Set.range x)) ≠ ⊤ :=
    ((Set.finite_range x).isCompact_convexHull (𝕜 := ℝ)).measure_lt_top.ne
  exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos d))
    (lt_of_lt_of_le hvol_pos (MeasureTheory.measureReal_mono hsub hfin))

private lemma transcendental_sigPolyHom_signedVolWord {d n : ℕ} (hd : 1 ≤ d) (hn : d + 1 ≤ n) :
    Transcendental ℝ (sigPolyHom d n (signedVolWord d)) := by
  refine MvPolynomial.transcendental_of_totalDegree_pos ?_
  rw [MvPolynomial.totalDegree_pos_iff_notMem_range_C]
  rintro ⟨r, hr⟩
  let x₀ : Fin n → Pt d := fun i ↦ EuclideanSpace.momentCurve d (i.1 : ℝ)
  have hpos : ∀ f : Fin (d + 1) ↪o Fin n,
      0 < (Affine.Simplex.borderedVertexMatrix (x₀ ∘ f)).det :=
    fun f ↦ isPositive_momentCurve (fun _ _ h ↦ Nat.cast_lt.mpr h) f
  have hgt : 0 < MvPolynomial.aeval (fun p : Fin n × Fin d ↦ x₀ p.1 p.2)
      (sigPolyHom d n (signedVolWord d)) := by
    rw [aeval_sigPolyHom (by omega : 1 ≤ n)]
    exact pos_plSig_signedVolWord_of_isPositive hd hn hpos
  have h0 : MvPolynomial.aeval (fun _ : Fin n × Fin d ↦ (0 : ℝ))
      (sigPolyHom d n (signedVolWord d)) = 0 := by
    let zPt : Fin n → Pt d := fun _ ↦ 0
    have hz : (fun p : Fin n × Fin d ↦ zPt p.1 p.2) = fun _ ↦ (0 : ℝ) := rfl
    rw [← hz, aeval_sigPolyHom (by omega : 1 ≤ n),
      plSig_signedVolWord_eq_sum_increments d (by omega : 1 ≤ n) zPt]
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    refine Finset.sum_eq_zero fun f _ ↦ ?_
    rw [show (Matrix.of fun i j : Fin d ↦
          (zPt ⟨(f j).1 + 1, by omega⟩ - zPt ⟨(f j).1, by omega⟩) i) = 0 from by
        ext i j; simp [zPt],
      Matrix.det_zero]
  have hr1 : MvPolynomial.aeval (fun p : Fin n × Fin d ↦ x₀ p.1 p.2)
      (sigPolyHom d n (signedVolWord d)) = r := by
    rw [← hr, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
  have hr0 : MvPolynomial.aeval (fun _ : Fin n × Fin d ↦ (0 : ℝ))
      (sigPolyHom d n (signedVolWord d)) = r := by
    rw [← hr, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
  linarith

/-- For `1 ≤ d`, `span {vol_d^k | k ≥ 0} ∩ I(PL^d_{d+2}) = {0}` inside `ℝ⟨1, ..., d⟩_⊔`. -/
theorem disjoint_adjoin_signedVolWord_plIdeal {d : ℕ} (hd : 1 ≤ d) :
    Submodule.span ℝ (Set.range fun k : ℕ ↦ signedVolWord d ^ k) ⊓
        (plIdeal d (d + 2)).restrictScalars ℝ = ⊥ := by
  rw [← adjoin_singleton_toSubmodule, eq_bot_iff]
  intro w hw
  rw [Submodule.mem_inf] at hw
  rcases hw with ⟨hw_adj, hw_pl⟩
  rw [Submodule.mem_bot]
  rw [Subalgebra.mem_toSubmodule, Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range]
    at hw_adj
  obtain ⟨P, rfl⟩ := hw_adj
  change Polynomial.aeval (signedVolWord d) P ∈ plIdeal d (d + 2) at hw_pl
  rw [mem_plIdeal_iff, ← Polynomial.aeval_algHom_apply] at hw_pl
  have hP0 : P = 0 := by
    by_contra hne
    exact (transcendental_sigPolyHom_signedVolWord hd (by omega)) ⟨P, hne, hw_pl⟩
  rw [hP0, map_zero]

/-- Equivalence between the quotient algebra form (L510) and direct-sum form (L512) of
`ConjOnlyVolForDPlusTwo d` (`1 ≤ d`). -/
theorem conjOnlyVolForDPlusTwo_iff {d : ℕ} (hd : 1 ≤ d) :
    ConjOnlyVolForDPlusTwo d ↔
      (invWords d (d + 2) (posMatStab d (d + 2))).toSubmodule =
        Submodule.span ℝ (Set.range fun k : ℕ ↦ signedVolWord d ^ k) ⊔
          (plIdeal d (d + 2)).restrictScalars ℝ := by
  rw [← adjoin_singleton_toSubmodule]
  let S : Subalgebra ℝ (STW d) := invWords d (d + 2) (posMatStab d (d + 2))
  have hvol_mem : signedVolWord d ∈ S :=
    signedVolWord_mem_posMatStab hd (by omega)
  constructor
  · intro hconj
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · intro w hw
      have hw_map : sigPolyHom d (d + 2) w ∈ S.map (sigPolyHom d (d + 2)) :=
        ⟨w, hw, rfl⟩
      rw [hconj, Algebra.adjoin_singleton_eq_range_aeval] at hw_map
      obtain ⟨P, hP⟩ := hw_map
      dsimp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hP
      have hdiff : w - Polynomial.aeval (signedVolWord d) P ∈
          (plIdeal d (d + 2)).restrictScalars ℝ := by
        change w - Polynomial.aeval (signedVolWord d) P ∈ plIdeal d (d + 2)
        rw [mem_plIdeal_iff, map_sub, ← Polynomial.aeval_algHom_apply, hP, sub_self]
      have h1 : Polynomial.aeval (signedVolWord d) P ∈
          (Algebra.adjoin ℝ {signedVolWord d}).toSubmodule := by
        rw [Subalgebra.mem_toSubmodule, Algebra.adjoin_singleton_eq_range_aeval]
        exact ⟨P, rfl⟩
      rw [← add_sub_cancel (Polynomial.aeval (signedVolWord d) P) w]
      exact Submodule.add_mem _ (Submodule.mem_sup_left h1) (Submodule.mem_sup_right hdiff)
    · intro w hw
      rw [Subalgebra.mem_toSubmodule] at hw ⊢
      exact (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hvol_mem)) hw
    · intro w hw
      exact (plIdeal_d_add_two_subset_invWords d hw).2
  · intro hsum
    ext Q
    simp only [Subalgebra.mem_map, Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hw' : w ∈ (Algebra.adjoin ℝ {signedVolWord d}).toSubmodule ⊔
          (plIdeal d (d + 2)).restrictScalars ℝ := hsum ▸ hw
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hw'
      rw [Subalgebra.mem_toSubmodule, Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range]
        at hu
      obtain ⟨P, rfl⟩ := hu
      change v ∈ plIdeal d (d + 2) at hv
      rw [mem_plIdeal_iff] at hv
      refine ⟨P, ?_⟩
      rw [map_add, hv, add_zero, Polynomial.aeval_algHom_apply]
    · rintro ⟨P, rfl⟩
      refine ⟨Polynomial.aeval (signedVolWord d) P, ?_, by rw [Polynomial.aeval_algHom_apply]⟩
      change Polynomial.aeval (signedVolWord d) P ∈ S.toSubmodule
      rw [hsum]
      refine Submodule.mem_sup_left ?_
      rw [Subalgebra.mem_toSubmodule, Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨P, rfl⟩

/-- `ConjOnlyVolForDPlusTwo 0` holds since `sigPolyHom 0 2` maps `STW 0` into `ℝ · 1`. -/
theorem conjOnlyVolForDPlusTwo_zero : ConjOnlyVolForDPlusTwo 0 := by
  unfold ConjOnlyVolForDPlusTwo
  ext Q
  simp only [Subalgebra.mem_map, Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range]
  constructor
  · rintro ⟨w, _, rfl⟩
    refine ⟨Polynomial.C (TauCeti.TensorWords.counit ℝ _ w.ofShuffle), ?_⟩
    rw [Polynomial.aeval_C, MvPolynomial.algebraMap_eq, sigPolyHom_apply]
    refine sigPolyLin_unique (n := 0 + 2) (by decide : 1 ≤ 2) fun x ↦ ?_
    rw [MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, plSig_def]
    have hx : (fun j : Fin 2 ↦ x (j.cast rfl)) = (fun _ : Fin 1 ↦ (0 : Pt 0)) ∘
        fun _ : Fin 2 ↦ (0 : Fin 1) := funext fun _ ↦ Subsingleton.elim _ _
    rw [hx, polygonalSignature_comp_monotone_surjective 1 0 (fun _ ↦ (0 : Pt 0))
      (fun _ ↦ (0 : Fin 1)) (fun _ _ _ ↦ le_rfl) (fun j ↦ ⟨(0 : Fin 2), (Fin.eq_zero j).symm⟩)]
    exact (PathSignature.polygonalSignature_zero_dim _ _).symm
  · rintro ⟨P, rfl⟩
    refine ⟨Polynomial.aeval (signedVolWord 0) P, ?_, by rw [Polynomial.aeval_algHom_apply]⟩
    rw [mem_invWords_iff (by decide : 1 ≤ 2)]
    intro σ _ x
    congr 1; funext j; exact Subsingleton.elim _ _

private lemma polygonalSignature_one_const_zero :
    ∀ (m : ℕ) (x : Fin (m + 1) → Pt 1) (k : ℕ),
      polygonalSignature x (tensorWord 1 fun _ : Fin k ↦ 0) =
        (k.factorial : ℝ)⁻¹ * (x (Fin.last m) 0 - x 0 0) ^ k
  | 0, x, k => by
    have h1 : WithConv.toConv (polygonalSignature x) = 1 := by
      rw [toConv_polygonalSignature_eq_listProd, List.ofFn_zero, List.prod_nil]
    have hc := LinearMap.congr_fun (congrArg WithConv.ofConv h1)
      (tensorWord 1 fun _ : Fin k ↦ 0)
    rw [WithConv.ofConv_toConv, LinearMap.convOne_def, WithConv.ofConv_toConv,
      LinearMap.comp_apply, Algebra.linearMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, TensorWords.counit_eq_counit] at hc
    rw [hc, show Fin.last 0 = (0 : Fin 1) from rfl, sub_self]
    rcases k with _ | k
    · have ht : tensorWord 1 (fun _ : Fin 0 ↦ (0 : Fin 1)) = 1 := by
        rw [tensorWord_def, TensorWords.one_eq_of_zero]
        exact TensorWords.of_tprod_congr ℝ _ fun i ↦ i.elim0
      rw [ht, TensorWords.counit_one, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one]
    · rw [tensorWord_def, TensorWords.counit_of_of_ne_zero ℝ _ k.succ_ne_zero,
        zero_pow k.succ_ne_zero, mul_zero]
  | m + 1, x, k => by
    have hsplit : WithConv.toConv (polygonalSignature x) =
        WithConv.toConv (pathSignature (AffineMap.lineMap (x 0) (x 1)) 0 1) *
          WithConv.toConv (polygonalSignature (Fin.tail x)) := by
      rw [toConv_polygonalSignature_eq_listProd, List.ofFn_succ, List.prod_cons]
      congr 1
      rw [toConv_polygonalSignature_eq_listProd]
      rfl
    have hev := LinearMap.congr_fun (congrArg WithConv.ofConv hsplit)
      (tensorWord 1 fun _ : Fin k ↦ 0)
    rw [WithConv.ofConv_toConv, convMul_tensorWord] at hev
    rw [hev]
    have hterm (j : Fin (k + 1)) :
        pathSignature (AffineMap.lineMap (x 0) (x 1)) 0 1
          (TensorWords.of ℝ (Dual 1) j.1
            (PiTensorProduct.tprod ℝ fun _ : Fin j.1 ↦ coordDual 1 0)) *
        polygonalSignature (Fin.tail x)
          (TensorWords.of ℝ (Dual 1) (k - j.1)
            (PiTensorProduct.tprod ℝ fun _ : Fin (k - j.1) ↦ coordDual 1 0)) =
        (k.factorial : ℝ)⁻¹ * ((k.choose j.1 : ℝ) *
          (x 1 0 - x 0 0) ^ j.1 * (x (Fin.last (m + 1)) 0 - x 1 0) ^ (k - j.1)) := by
      rw [pathSignature_lineMap, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← tensorWord_def (u := fun _ : Fin (k - j.1) ↦ (0 : Fin 1)),
        polygonalSignature_one_const_zero m (Fin.tail x) (k - j.1)]
      simp only [coordDual_apply, PiLp.sub_apply, Fin.tail_def]
      have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
      rw [hlast]
      have hjle : j.1 ≤ k := Nat.lt_succ_iff.mp j.isLt
      have hc : (k.choose j.1 : ℝ) * (k.factorial : ℝ)⁻¹ =
          (j.1.factorial : ℝ)⁻¹ * ((k - j.1).factorial : ℝ)⁻¹ := by
        have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hjf : (j.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j.1)
        have hkjf : ((k - j.1).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - j.1))
        have hkr : (k.choose j.1 : ℝ) * (j.1.factorial : ℝ) * ((k - j.1).factorial : ℝ) =
            (k.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjle
        field_simp; linarith
      calc ((j.1.factorial : ℝ)⁻¹ * (x 1 0 - x 0 0) ^ j.1) *
            (((k - j.1).factorial : ℝ)⁻¹ * (x (Fin.last (m + 1)) 0 - x 1 0) ^ (k - j.1))
          = ((j.1.factorial : ℝ)⁻¹ * ((k - j.1).factorial : ℝ)⁻¹) *
              ((x 1 0 - x 0 0) ^ j.1 * (x (Fin.last (m + 1)) 0 - x 1 0) ^ (k - j.1)) := by ring
        _ = ((k.choose j.1 : ℝ) * (k.factorial : ℝ)⁻¹) *
              ((x 1 0 - x 0 0) ^ j.1 * (x (Fin.last (m + 1)) 0 - x 1 0) ^ (k - j.1)) := by rw [hc]
        _ = (k.factorial : ℝ)⁻¹ * ((k.choose j.1 : ℝ) *
              (x 1 0 - x 0 0) ^ j.1 * (x (Fin.last (m + 1)) 0 - x 1 0) ^ (k - j.1)) := by ring
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range fun j ↦
      (k.choose j : ℝ) * (x 1 0 - x 0 0) ^ j * (x (Fin.last (m + 1)) 0 - x 1 0) ^ (k - j)]
    have hap := add_pow (x 1 0 - x 0 0) (x (Fin.last (m + 1)) 0 - x 1 0) k
    rw [show (x 1 0 - x 0 0) + (x (Fin.last (m + 1)) 0 - x 1 0) =
      x (Fin.last (m + 1)) 0 - x 0 0 by ring] at hap
    rw [hap]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma signedVolWord_one_pow (k : ℕ) :
    signedVolWord 1 ^ k = (k.factorial : ℝ) • shuffleWord 1 (fun _ : Fin k ↦ 0) := by
  have h1 : signedVolWord 1 = shuffleWord 1 (fun _ : Fin 1 ↦ 0) := by
    rw [signedVolWord_def, Fintype.sum_eq_single (1 : Equiv.Perm (Fin 1))
      fun σ hne ↦ absurd (Subsingleton.elim σ 1) hne]
    simp [show (fun _ : Fin 1 ↦ (0 : Fin 1)) = (id : Fin 1 → Fin 1) from
      funext fun i ↦ Subsingleton.elim _ _]
  refine ShuffleTensorWords.ext (PathSignature.eq_of_forall_polygonalSignature_eq fun m x ↦ ?_)
  have hpow : polygonalSignature x ((signedVolWord 1 ^ k).ofShuffle) =
      (polygonalSignature x (signedVolWord 1).ofShuffle) ^ k := by
    have hZ := PathSignature.isPiecewiseC1On_polygonalPath x
    rw [PathSignature.polygonalSignature_def,
      ← pathSignatureAlgHom_apply (PathSignature.polygonalPath x) 0 1 hZ, map_pow,
      pathSignatureAlgHom_apply (PathSignature.polygonalPath x) 0 1 hZ,
      ← PathSignature.polygonalSignature_def]
  rw [hpow, h1, ofShuffle_shuffleWord, polygonalSignature_one_const_zero m x 1,
    Nat.factorial_one, Nat.cast_one, inv_one, one_mul, pow_one,
    TauCeti.ShuffleTensorWords.ofShuffle_smul, ofShuffle_shuffleWord, map_smul, smul_eq_mul,
    polygonalSignature_one_const_zero m x k]
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp

private lemma surjective_aeval_signedVolWord_one :
    Function.Surjective (Polynomial.aeval (signedVolWord 1) : Polynomial ℝ →ₐ[ℝ] STW 1) := by
  classical
  intro w
  let P : Polynomial ℝ := ∑ k ∈ w.ofShuffle.support,
    Polynomial.C (((wordBasis 1 k).repr (w.ofShuffle k) fun _ ↦ 0) * (k.factorial : ℝ)⁻¹) *
      Polynomial.X ^ k
  have hsum : (Polynomial.aeval (signedVolWord 1) P).ofShuffle = w.ofShuffle := by
    dsimp only [P]
    rw [map_sum]
    change (ShuffleTensorWords.toShuffle ℝ _).symm (∑ k ∈ w.ofShuffle.support, _) = _
    rw [map_sum]
    have hterm (k : ℕ) :
        (ShuffleTensorWords.toShuffle ℝ _).symm
          (Polynomial.aeval (signedVolWord 1)
            (Polynomial.C
              (((wordBasis 1 k).repr (w.ofShuffle k) fun _ ↦ 0) * (k.factorial : ℝ)⁻¹) *
              Polynomial.X ^ k)) =
          DirectSum.of (fun n ↦ TensorPower ℝ n (Dual 1)) k (w.ofShuffle k) := by
      rw [ShuffleTensorWords.toShuffle_symm_apply]
      have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Polynomial.aeval_X_pow,
        signedVolWord_one_pow, smul_mul_assoc, one_mul, smul_smul, mul_assoc, inv_mul_cancel₀ hkf,
        mul_one, TauCeti.ShuffleTensorWords.ofShuffle_smul, ofShuffle_shuffleWord, tensorWord_def]
      have hrep : w.ofShuffle k =
          ((wordBasis 1 k).repr (w.ofShuffle k) fun _ ↦ 0) •
            PiTensorProduct.tprod ℝ (fun _ : Fin k ↦ coordDual 1 0) := by
        conv_lhs => rw [← (wordBasis 1 k).sum_repr (w.ofShuffle k)]
        rw [Fintype.sum_eq_single (fun _ : Fin k ↦ (0 : Fin 1)) fun u hne ↦
          absurd (funext fun i ↦ Subsingleton.elim (u i) 0) hne, wordBasis_apply]
      rw [TensorWords.of_def, DirectSum.lof_eq_of]
      conv_rhs => rw [hrep, DirectSum.of_smul]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
    exact DirectSum.sum_support_of w.ofShuffle
  exact ⟨P, ShuffleTensorWords.ext hsum⟩

/-- Algebra isomorphism `STW 1 ≃ₐ[ℝ] Polynomial ℝ` sending `vol_1` to `X` (for 1D paths). -/
noncomputable def stwOneAlgEquivPolynomial :
    TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin 1))) ≃ₐ[ℝ] Polynomial ℝ :=
  (AlgEquiv.ofBijective (Polynomial.aeval (signedVolWord 1)) ⟨fun P Q hPQ ↦ by
    have hcomp := congrArg (sigPolyHom 1 2) hPQ
    rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply, ← sub_eq_zero,
      ← map_sub] at hcomp
    exact sub_eq_zero.mp (by
      by_contra hne
      exact (transcendental_sigPolyHom_signedVolWord le_rfl le_rfl) ⟨P - Q, hne, hcomp⟩),
    surjective_aeval_signedVolWord_one⟩).symm

/-- For `d = 1` and all `2 ≤ n`, `sigPolyHom 1 n` is injective, so `plIdeal 1 n = ⊥`. -/
theorem plIdeal_one_eq_bot {n : ℕ} (hn : 2 ≤ n) : plIdeal 1 n = ⊥ := by
  rw [eq_bot_iff]
  intro w hw
  rw [Ideal.mem_bot]
  rw [mem_plIdeal_iff] at hw
  obtain ⟨P, rfl⟩ := surjective_aeval_signedVolWord_one w
  rw [← Polynomial.aeval_algHom_apply] at hw
  have hP0 : P = 0 := by
    by_contra hne
    exact (transcendental_sigPolyHom_signedVolWord le_rfl hn) ⟨P, hne, hw⟩
  rw [hP0, map_zero]

/-- `ConjOnlyVolForDPlusTwo 1` holds because `Inv^1_3 = ⊤ = ℝ[vol_1]`. -/
theorem conjOnlyVolForDPlusTwo_one : ConjOnlyVolForDPlusTwo 1 := by
  unfold ConjOnlyVolForDPlusTwo
  ext Q
  simp only [Subalgebra.mem_map, Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range]
  constructor
  · rintro ⟨w, _, rfl⟩
    obtain ⟨P, rfl⟩ := surjective_aeval_signedVolWord_one w
    exact ⟨P, by rw [Polynomial.aeval_algHom_apply]⟩
  · rintro ⟨P, rfl⟩
    refine ⟨Polynomial.aeval (signedVolWord 1) P, ?_, by rw [Polynomial.aeval_algHom_apply]⟩
    rw [posMatStab_one_eq_bot (1 + 2), invWords_bot]
    trivial

end OnlyVolConjecture

/-! ### 3. Exact descriptions of `Inv^d_{≥ d+3}` (`L575–581`, `L621–629`) -/

private lemma cycleRight_eq_finRotate (n : ℕ) : cycleRight n = finRotate n := by
  rcases n with _ | _ | m
  · exact Subsingleton.elim _ _
  · ext i; simp [Fin.eq_zero i]
  · ext i
    rw [cycleRight_apply, finRotate_apply]

private def padTo {m n : ℕ} (hm : 1 ≤ m) (i : Fin n) : Fin m :=
  ⟨min i.1 (m - 1), by omega⟩

private lemma monotone_padTo {m n : ℕ} (hm : 1 ≤ m) :
    Monotone (padTo (n := n) hm) := fun _ _ hab ↦
  Fin.le_def.mpr (min_le_min hab le_rfl)

private lemma surjective_padTo {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    Function.Surjective (padTo (n := n) hm) := fun j ↦
  ⟨⟨j.1, by omega⟩, Fin.ext (by dsimp [padTo]; have := j.isLt; omega)⟩

private lemma polygonalSignature_comp_padTo {d m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (x : Fin m → Pt d) (w : TW d) :
    plSig (by omega : 1 ≤ n) (x ∘ padTo hm) w = plSig hm x w := by
  rw [plSig_def, plSig_def]
  exact polygonalSignature_comp_monotone_surjective (n - 1) (m - 1)
    (fun j ↦ x (j.cast (Nat.sub_add_cancel hm)))
    (fun j ↦ (padTo hm (j.cast (Nat.sub_add_cancel (by omega : 1 ≤ n)))).cast
      (Nat.sub_add_cancel hm).symm)
    (fun a b hab ↦ monotone_padTo hm hab)
    (fun j ↦ by
      obtain ⟨i, hi⟩ := surjective_padTo hm hmn (j.cast (Nat.sub_add_cancel hm))
      exact ⟨i.cast (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm, Fin.ext (by simp [hi])⟩)
    w

private lemma polygonalSignature_rev_padTo {d m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (x : Fin m → Pt d) (w : TW d) :
    plSig (by omega : 1 ≤ n) (permPts Fin.revPerm (x ∘ padTo hm)) w =
      plSig hm (permPts Fin.revPerm x) w := by
  have heq : permPts Fin.revPerm (x ∘ padTo (n := n) hm) =
      permPts Fin.revPerm x ∘ (Fin.revPerm ∘ padTo (n := n) hm ∘ Fin.revPerm) := by
    ext i r
    simp [permPts_apply]
  rw [heq, plSig_def, plSig_def]
  refine polygonalSignature_comp_monotone_surjective (n - 1) (m - 1)
    (fun j ↦ permPts Fin.revPerm x (j.cast (Nat.sub_add_cancel hm)))
    (fun j ↦ ((Fin.revPerm ∘ padTo hm ∘ Fin.revPerm)
      (j.cast (Nat.sub_add_cancel (by omega : 1 ≤ n)))).cast (Nat.sub_add_cancel hm).symm)
    (fun a b hab ↦ by
      simp only [Function.comp_apply, Fin.le_def, Fin.val_cast, Fin.revPerm_apply, Fin.val_rev]
      have h1 : (padTo hm (Fin.cast (Nat.sub_add_cancel (by omega : 1 ≤ n)) b).rev).1 ≤
          (padTo hm (Fin.cast (Nat.sub_add_cancel (by omega : 1 ≤ n)) a).rev).1 :=
        monotone_padTo hm (Fin.le_def.mpr (by
          rw [Fin.val_rev, Fin.val_rev, Fin.val_cast, Fin.val_cast]
          exact Nat.sub_le_sub_left (Nat.succ_le_succ hab) n))
      omega)
    (fun j ↦ by
      obtain ⟨i, hi⟩ := surjective_padTo hm hmn (Fin.revPerm (j.cast (Nat.sub_add_cancel hm)))
      refine ⟨(Fin.revPerm i).cast (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm, Fin.ext ?_⟩
      simp only [Function.comp_apply, Fin.val_cast]
      have hid : Fin.revPerm (padTo hm (Fin.revPerm (Fin.revPerm i))) =
          j.cast (Nat.sub_add_cancel hm) := by
        rw [show Fin.revPerm (Fin.revPerm i) = i from Fin.rev_rev i, hi]
        exact Fin.rev_rev _
      exact congrArg Fin.val hid)
    w

private lemma plSig_eq_polygonalSignature_vi {d m : ℕ} (x : Fin (m + 1) → Pt d) (w : TW d) :
    plSig (by omega : 1 ≤ m + 1) x w = polygonalSignature x w := by
  rw [plSig_def]
  exact congrArg (fun f ↦ polygonalSignature f w) (funext fun _ ↦ rfl)

private lemma toConv_lineMap_self_vi {d : ℕ} (v : Pt d) :
    WithConv.toConv (pathSignature (AffineMap.lineMap v v) 0 1) = 1 := by
  refine WithConv.ext (TensorWords.linearMap_ext ℝ _ fun k φ ↦ ?_)
  rw [WithConv.ofConv_toConv, LinearMap.convOne_def, WithConv.ofConv_toConv, LinearMap.comp_apply,
    Algebra.linearMap_apply, Algebra.algebraMap_self, RingHom.id_apply, pathSignature_lineMap,
    TensorWords.counit_eq_counit]
  rcases k with _ | k
  · rw [Fin.prod_univ_zero, Nat.factorial_zero, Nat.cast_one, inv_one, mul_one,
      show TensorWords.of ℝ _ 0 (PiTensorProduct.tprod ℝ φ) = 1 from by
        rw [TensorWords.one_eq_of_zero]; exact TensorWords.of_tprod_congr ℝ _ fun i ↦ i.elim0,
      TensorWords.counit_one]
  · simp [sub_self, TensorWords.counit_of_of_ne_zero ℝ _ k.succ_ne_zero]

private lemma fin_castSucc_add_one_vi {n : ℕ} (j : Fin n) :
    (j.castSucc + 1 : Fin (n + 1)) = j.succ := by
  rcases n with _ | n
  · exact j.elim0
  · exact Fin.ext (by
      simp only [Fin.val_add, Fin.val_castSucc, Fin.val_one, Fin.val_succ]
      exact Nat.mod_eq_of_lt (by have := j.isLt; omega))

private lemma fin_succ_sub_one_vi {n : ℕ} (j : Fin n) :
    (j.succ - 1 : Fin (n + 1)) = j.castSucc :=
  sub_eq_of_eq_add (fin_castSucc_add_one_vi j).symm

private lemma plSig_cycleRight_snoc {d N : ℕ} (hN : 1 ≤ N) (y : Fin N → Pt d) (w : TW d) :
    plSig (by omega : 1 ≤ N + 1)
        (permPts (cycleRight (N + 1)) (Fin.snoc y (y ⟨0, hN⟩))) w =
      plSig hN y w := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [plSig_eq_polygonalSignature_vi, plSig_eq_polygonalSignature_vi]
  refine LinearMap.congr_fun (congrArg WithConv.ofConv
    (show WithConv.toConv (polygonalSignature _) =
      WithConv.toConv (polygonalSignature _) from ?_)) w
  rw [toConv_polygonalSignature_eq_listProd, List.ofFn_succ,
    show permPts (cycleRight (k + 1 + 1)) (Fin.snoc y (y ⟨0, hN⟩)) (0 : Fin (k + 1)).castSucc =
      y 0 from by
      rw [permPts_cycleRight_apply, Fin.castSucc_zero, zero_sub,
        show (-1 : Fin (k + 1 + 1)) = Fin.last (k + 1) from Fin.ext (by simp [Fin.val_neg]),
        Fin.snoc_last]; rfl,
    show permPts (cycleRight (k + 1 + 1)) (Fin.snoc y (y ⟨0, hN⟩)) (0 : Fin (k + 1)).succ =
      y 0 from by
      rw [permPts_cycleRight_apply, fin_succ_sub_one_vi, Fin.snoc_castSucc],
    List.prod_cons, toConv_lineMap_self_vi, one_mul, toConv_polygonalSignature_eq_listProd]
  congr 2; funext i
  rw [permPts_cycleRight_apply, permPts_cycleRight_apply, Fin.castSucc_succ,
    fin_succ_sub_one_vi, fin_succ_sub_one_vi, Fin.snoc_castSucc, Fin.snoc_castSucc]

private lemma plSig_cycleRight_inv_cons {d N : ℕ} (hN : 1 ≤ N) (y : Fin N → Pt d) (w : TW d) :
    plSig (by omega : 1 ≤ N + 1)
        (permPts (cycleRight (N + 1))⁻¹ (Fin.cons (y ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) y)) w =
      plSig hN y w := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [plSig_eq_polygonalSignature_vi, plSig_eq_polygonalSignature_vi]
  refine LinearMap.congr_fun (congrArg WithConv.ofConv
    (show WithConv.toConv (polygonalSignature _) =
      WithConv.toConv (polygonalSignature _) from ?_)) w
  rw [toConv_polygonalSignature_eq_listProd, List.ofFn_succ', List.concat_eq_append,
    List.prod_append, List.prod_cons, List.prod_nil, mul_one,
    show permPts (cycleRight (k + 1 + 1))⁻¹ (Fin.cons _ y) (Fin.last k).castSucc =
      y ⟨k, by omega⟩ from by
      rw [permPts_cycleRight_inv_apply, fin_castSucc_add_one_vi, Fin.cons_succ]; rfl,
    show permPts (cycleRight (k + 1 + 1))⁻¹ (Fin.cons _ y) (Fin.last k).succ =
      y ⟨k, by omega⟩ from by
      rw [permPts_cycleRight_inv_apply, Fin.succ_last, Fin.last_add_one, Fin.cons_zero]; rfl,
    toConv_lineMap_self_vi, mul_one, toConv_polygonalSignature_eq_listProd]
  congr 2; funext i
  rw [permPts_cycleRight_inv_apply, permPts_cycleRight_inv_apply,
    fin_castSucc_add_one_vi, Fin.cons_succ, ← Fin.castSucc_succ, fin_castSucc_add_one_vi,
    Fin.cons_succ]

/-- **`prop:inv geq3 odd` (L575–581)**: for odd `d`, `Inv^d_{≥ d+3} = TimeRevInv^d` if
`Even ((d + 1) / 2)` and `⊤` if `Odd ((d + 1) / 2)`. -/
theorem prop_inv_geq3_odd {d : ℕ} (hd : Odd d) :
    invWordsGeq d = if Even ((d + 1) / 2) then timeRevInv d else ⊤ := by
  have hrev_eq : ∀ {M : ℕ} (y : Fin M → Pt d),
      permPts (Fin.revPerm : Equiv.Perm (Fin M)) y = y ∘ Fin.rev := fun {M} y ↦ funext fun i ↦ by
    rw [permPts_apply, show (Fin.revPerm : Equiv.Perm (Fin M))⁻¹ = Fin.revPerm from
      inv_eq_of_mul_eq_one_left (Equiv.Perm.ext Fin.rev_rev)]
    rfl
  by_cases hdiv : Even ((d + 1) / 2)
  · rw [ite_eq_left hdiv]
    ext w
    rw [mem_invWordsGeq_iff, mem_timeRevInv_iff_forall_plSig_rev]
    constructor
    · intro hw m hm x
      let N := m + (d + 3)
      have hN : d + 3 ≤ N := by omega
      have hmem : (Fin.revPerm : Equiv.Perm (Fin N)) ∈ posMatStab d N := by
        rw [posMatStab_odd_ge_even hd hN hdiv]; exact Subgroup.mem_zpowers _
      have hinv := (mem_invWords_iff (by omega : 1 ≤ N) (posMatStab d N) w).mp
        (hw N hN) Fin.revPerm hmem (x ∘ padTo hm)
      rwa [polygonalSignature_rev_padTo hm (by omega) x,
        polygonalSignature_comp_padTo hm (by omega) x, hrev_eq] at hinv
    · intro hrev n hn
      rw [posMatStab_odd_ge_even hd hn hdiv, mem_invWords_iff (by omega : 1 ≤ n)]
      intro σ hσ x
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hσ
      have hrev2 : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 :=
        Equiv.Perm.ext Fin.rev_rev
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hpow : (Fin.revPerm : Equiv.Perm (Fin n)) ^ (m + m) = 1 := by
          rw [← two_mul, zpow_mul, zpow_two, hrev2, one_zpow]
        rw [hpow, permPts_one]
      · have hpow : (Fin.revPerm : Equiv.Perm (Fin n)) ^ (2 * m + 1) = Fin.revPerm := by
          rw [zpow_add, zpow_mul, zpow_two, hrev2, one_zpow, one_mul, zpow_one]
        rw [hpow, hrev_eq]
        exact hrev n (by omega) x
  · rw [ite_eq_right hdiv, eq_top_iff]
    intro w _
    rw [mem_invWordsGeq_iff]
    intro n hn
    have hbot : posMatStab d n = ⊥ :=
      posMatStab_odd_ge_odd hd hn (Nat.not_even_iff_odd.mp hdiv)
    rw [hbot, invWords_bot]; trivial

/-- **`prop:inv_loopclosure_timerev` (L621–629)**: for even `d`,
`Inv^d_{≥ d+3} = LoopClosureInv^d ⊓ TimeRevInv^d` if `Even (d / 2)` and `LoopClosureInv^d` if
`Odd (d / 2)`. -/
theorem prop_inv_loopclosure_timerev {d : ℕ} (hd : Even d) :
    invWordsGeq d =
      if Even (d / 2) then loopClosureInv d ⊓ timeRevInv d else loopClosureInv d := by
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · have hev : Even (0 / 2) := by decide
    rw [ite_eq_left hev]
    have h1 : invWordsGeq 0 = ⊤ := eq_top_iff.mpr fun w _ n hn ↦ by
      rw [mem_invWords_iff (by omega : 1 ≤ n)]; intro σ _ x
      congr 1; funext j; exact Subsingleton.elim _ _
    have h2 : loopClosureInv 0 = ⊤ := eq_top_iff.mpr fun w _ ↦ by
      rw [mem_loopClosureInv_iff]; intro n hn x
      have hp1 : plPath (by omega : 1 ≤ n + 1) (Fin.snoc x (x ⟨0, hn⟩)) = fun _ ↦ 0 :=
        funext fun _ ↦ Subsingleton.elim _ _
      have hp2 : plPath (by omega : 1 ≤ n + 1)
          (Fin.cons (x ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) x) = fun _ ↦ 0 :=
        funext fun _ ↦ Subsingleton.elim _ _
      have hp0 : plPath hn x = fun _ ↦ 0 := funext fun _ ↦ Subsingleton.elim _ _
      simp_rw [plSig_eq_evalSignature, evalSignature_def, hp1, hp2, hp0]; exact ⟨trivial, trivial⟩
    have h3 : timeRevInv 0 = ⊤ := eq_top_iff.mpr fun w _ ↦ by
      rw [mem_timeRevInv_iff_forall_plSig_rev]; intro n hn x
      congr 1; funext j; exact Subsingleton.elim _ _
    rw [h1, h2, h3, top_inf_eq]
  have hd2 : 2 ≤ d := by obtain ⟨k, rfl⟩ := hd; omega
  have hloop_of_ge : ∀ w ∈ invWordsGeq d,
      (∀ n, d + 3 ≤ n → cycleRight n ∈ posMatStab d n) → w ∈ loopClosureInv d := by
    intro w hw hcyc
    rw [mem_loopClosureInv_iff]
    intro m hm x
    let N := m + (d + 3)
    let y : Fin N → Pt d := x ∘ padTo hm
    have hN : 1 ≤ N := by omega
    have hN1 : d + 3 ≤ N + 1 := by omega
    have hr := (mem_invWords_iff (by omega : 1 ≤ N + 1) (posMatStab d (N + 1)) w).mp
      (hw (N + 1) hN1) (cycleRight (N + 1)) (hcyc (N + 1) hN1) (Fin.snoc y (y ⟨0, hN⟩))
    have hl := (mem_invWords_iff (by omega : 1 ≤ N + 1) (posMatStab d (N + 1)) w).mp
      (hw (N + 1) hN1) (cycleRight (N + 1))⁻¹
      ((posMatStab d (N + 1)).inv_mem (hcyc (N + 1) hN1))
      (Fin.cons (y ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) y)
    rw [plSig_cycleRight_snoc hN y, polygonalSignature_comp_padTo hm (by omega) x] at hr
    rw [plSig_cycleRight_inv_cons hN y, polygonalSignature_comp_padTo hm (by omega) x] at hl
    have hy0 : y ⟨0, hN⟩ = x ⟨0, hm⟩ := rfl
    have hyl : y ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = x ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ :=
      congrArg x (Fin.ext (by dsimp [padTo]; omega))
    have hpx := isPiecewiseC1On_plPath hm x
    have hpy := isPiecewiseC1On_plPath hN y
    have hsig : pathSignature (plPath hN y) 0 1 = pathSignature (plPath hm x) 0 1 := by
      refine LinearMap.ext fun u ↦ ?_
      rw [← evalSignature_def, ← plSig_eq_evalSignature, ← evalSignature_def,
        ← plSig_eq_evalSignature]
      exact polygonalSignature_comp_padTo hm (by omega) x u
    have hsn : plSig (by omega : 1 ≤ m + 1) (Fin.snoc x (x ⟨0, hm⟩)) w.ofShuffle =
        plSig (by omega : 1 ≤ N + 1) (Fin.snoc y (y ⟨0, hN⟩)) w.ofShuffle := by
      rw [plSig_snoc_eq_concatPath hm x (x ⟨0, hm⟩), plSig_snoc_eq_concatPath hN y (y ⟨0, hN⟩)]
      rw [chen_identity hpx (isPiecewiseC1On_plPath (by decide : 1 ≤ 2) _) (by simp)]
      rw [chen_identity hpy (isPiecewiseC1On_plPath (by decide : 1 ≤ 2) _) (by simp)]
      rw [hsig, hy0, hyl]
    have hco : plSig (by omega : 1 ≤ m + 1)
          (Fin.cons (x ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩) x) w.ofShuffle =
        plSig (by omega : 1 ≤ N + 1)
          (Fin.cons (y ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) y) w.ofShuffle := by
      rw [plSig_cons_eq_concatPath hm x _, plSig_cons_eq_concatPath hN y _]
      rw [chen_identity (isPiecewiseC1On_plPath (by decide : 1 ≤ 2) _) hpx (by simp)]
      rw [chen_identity (isPiecewiseC1On_plPath (by decide : 1 ≤ 2) _) hpy (by simp)]
      rw [hsig, hy0, hyl]
    exact ⟨hsn.trans hr.symm, hco.trans hl.symm⟩
  have hrev_eq : ∀ {M : ℕ} (y : Fin M → Pt d),
      permPts (Fin.revPerm : Equiv.Perm (Fin M)) y = y ∘ Fin.rev := fun {M} y ↦ funext fun i ↦ by
    rw [permPts_apply, show (Fin.revPerm : Equiv.Perm (Fin M))⁻¹ = Fin.revPerm from
      inv_eq_of_mul_eq_one_left (Equiv.Perm.ext Fin.rev_rev)]
    rfl
  by_cases hdiv : Even (d / 2)
  · rw [ite_eq_left hdiv]
    ext w
    rw [show w ∈ loopClosureInv d ⊓ timeRevInv d ↔
        w ∈ loopClosureInv d ∧ w ∈ timeRevInv d from Iff.rfl, mem_invWordsGeq_iff]
    constructor
    · intro hw
      refine ⟨hloop_of_ge w (fun n hn ↦ hw n hn) fun n hn ↦ ?_, ?_⟩
      · rw [cycleRight_eq_finRotate, mem_posMatStab_iff]
        intro x hx
        exact isPositiveMatrix_iff.mpr (isPositive_permPts_finRotate_of_even hd (by omega)
          (isPositiveMatrix_iff.mp hx))
      · rw [mem_timeRevInv_iff_forall_plSig_rev]
        intro m hm x
        let N := m + (d + 3)
        have hmem : (Fin.revPerm : Equiv.Perm (Fin N)) ∈ posMatStab d N := by
          rw [posMatStab_even_ge_even hd2 hd (by omega) hdiv]
          exact revPerm_mem_cyclicPolytopeAut d N
        have hinv := (mem_invWords_iff (by omega : 1 ≤ N) (posMatStab d N) w).mp
          (hw N (by omega)) Fin.revPerm hmem (x ∘ padTo hm)
        rwa [polygonalSignature_rev_padTo hm (by omega) x,
          polygonalSignature_comp_padTo hm (by omega) x, hrev_eq] at hinv
    · rintro ⟨hloop, hrev⟩ n hn
      rw [mem_invWords_iff (by omega : 1 ≤ n)]
      intro σ hσ
      have hsub := posMatStab_even_ge_even hd2 hd hn hdiv
      have hcle := cyclicPolytopeAut_even_ge_le_closure hd2 hd hn (hsub ▸ hσ)
      clear hσ
      induction hcle using Subgroup.closure_induction with
      | mem g hg =>
        rcases hg with rfl | rfl
        · intro x
          rw [hrev_eq]
          exact (mem_timeRevInv_iff_forall_plSig_rev d w).mp hrev n (by omega) x
        · intro x
          rw [← cycleRight_eq_finRotate]
          exact (mem_invWords_iff (by omega : 1 ≤ n) _ w).mp
            ((mem_loopClosureInv_iff_forall_cycleRight d w).mp hloop n (by omega))
            (cycleRight n) (Subgroup.mem_zpowers _) x
      | one => intro x; simp
      | mul a b _ _ ha hb =>
        intro x; rw [permPts_mul, ha, hb]
      | inv a _ ha =>
        intro x
        simpa only [permPts_permPts_inv] using (ha (permPts a⁻¹ x)).symm
  · rw [ite_eq_right hdiv]
    have hodd : Odd (d / 2) := Nat.not_even_iff_odd.mp hdiv
    ext w
    rw [mem_invWordsGeq_iff]
    constructor
    · intro hw
      refine hloop_of_ge w hw fun n hn ↦ ?_
      rw [posMatStab_even_ge_odd hd2 hd hn hodd, cycleRight_eq_finRotate]
      exact Subgroup.mem_zpowers _
    · intro hloop n hn
      rw [posMatStab_even_ge_odd hd2 hd hn hodd, ← cycleRight_eq_finRotate]
      exact (mem_loopClosureInv_iff_forall_cycleRight d w).mp hloop n (by omega)

/-! ### 4. Main theorem `thm:abundant invariants` (`L152–154`, `L631–647`) -/

section AbundantInvariantsMain

/-- **`thm:abundant invariants` (L152–154, L631–647)** for `2 ≤ d`:
`Inv^d_{≥ d+3} ∩ I(PL^d_{d+2})` (and in particular `Inv^d`) contains an infinite
algebraically independent subset over `ℝ` (with respect to the shuffle product), and neither
`Algebra.adjoin ℝ (Inv^d_{≥ d+3} ∩ I(PL^d_{d+2}))` nor `Inv^d` is of finite type over `ℝ`.
(See `ErrataCounterexamples.lean` for failure when `d = 0, 1`.) -/
theorem thm_abundant_invariants {d : ℕ} (hd : 2 ≤ d) :
    ∃ U : Set (TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))),
      U ⊆ (invWordsGeq d : Set _) ∩ (plIdeal d (d + 2) : Set _) ∧
      U ⊆ (invWordsAll d : Set _) ∧
      U.Infinite ∧
      AlgebraicIndependent ℝ ((↑) : U →
        TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) ∧
      ¬ Algebra.FiniteType ℝ
        (Algebra.adjoin ℝ
          ((invWordsGeq d :
              Set (TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d))))) ∩
            (plIdeal d (d + 2) :
              Set (TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d))))))) ∧
      ¬ Algebra.FiniteType ℝ (invWordsAll d) := by
  have hsym_mem : ∀ m : ℕ, symLoopWord d m ∈ invWordsGeq d := by
    intro m
    rcases Nat.even_or_odd d with hd_ev | hd_od
    · rw [prop_inv_loopclosure_timerev hd_ev]
      split_ifs
      · exact ⟨symLoopWord_mem_loopClosureInv d m, symLoopWord_mem_timeRevInv d m⟩
      · exact symLoopWord_mem_loopClosureInv d m
    · rw [prop_inv_geq3_odd hd_od]
      split_ifs
      · exact symLoopWord_mem_timeRevInv d m
      · trivial
  have hTind : AlgebraicIndependent ℝ
      ((↑) : Set.range (symLoopWord d) → STW d) :=
    (algebraicIndependent_symLoopWord hd).coe_range
  have hTinf : (Set.range (symLoopWord d)).Infinite :=
    Set.infinite_range_of_injective (algebraicIndependent_symLoopWord hd).injective
  have hTS : Set.range (symLoopWord d) ⊆ (invWordsGeq d : Set _) := by
    rintro _ ⟨m, rfl⟩; exact hsym_mem m
  obtain ⟨U, hU_sub, hU_inf, hU_ind⟩ :=
    Subalgebra.exists_infinite_algebraicIndependent_inter_ker_of_mvPolynomial
      (sigPolyHom d (d + 2)) (invWordsGeq d) hTS hTinf hTind
  obtain ⟨z, hz_mem, hz_ker, hz_ind⟩ :=
    Subalgebra.exists_algebraicIndependent_mem_ker_of_mvPolynomial
      (sigPolyHom d (d + 2)) (invWordsGeq d) hsym_mem (algebraicIndependent_symLoopWord hd)
  have hker_eq : (RingHom.ker (sigPolyHom d (d + 2)).toRingHom : Set (STW d)) =
      (plIdeal d (d + 2) : Set (STW d)) := by
    ext w
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      SetLike.mem_coe, mem_plIdeal_iff]
  rw [hker_eq] at hU_sub
  have hU_all : U ⊆ (invWordsAll d : Set _) := fun w hw ↦ by
    have hhw := hU_sub hw
    have hpl := plIdeal_d_add_two_subset_invWords d hhw.2
    rw [SetLike.mem_coe, invWordsAll_eq_inf]
    exact ⟨⟨hpl.1, hpl.2⟩, hhw.1⟩
  have hz_all : ∀ n, z n ∈ invWordsAll d := fun n ↦ by
    have hpl := plIdeal_d_add_two_subset_invWords d
      ((mem_plIdeal_iff d (d + 2) (z n)).mpr (hz_ker n))
    rw [invWordsAll_eq_inf]
    exact ⟨⟨hpl.1, hpl.2⟩, hz_mem n⟩
  have hnot := Subalgebra.not_finiteType_adjoin_inter_ker_of_mvPolynomial
    (sigPolyHom d (d + 2)) (invWordsGeq d) hsym_mem (algebraicIndependent_symLoopWord hd)
  rw [hker_eq] at hnot
  exact ⟨U, hU_sub, hU_all, hU_inf, hU_ind, hnot,
    Subalgebra.not_finiteType_of_algebraicIndependent (invWordsAll d) hz_all hz_ind⟩

end AbundantInvariantsMain

/-! ### 5. Section 6 Outlook (`L657–730`) -/

section Outlook

private def intDet3 (p q r : Fin 2 → ℤ) : ℤ :=
  (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)

private def quadZ : Fin 4 → Fin 2 → ℤ := ![ ![0, 0], ![1, 0], ![1, 1], ![0, 1] ]

private noncomputable def quadPt : Fin 4 → Pt 2 :=
  fun i ↦ WithLp.toLp 2 fun j ↦ (quadZ i j : ℝ)

private lemma perm_fin3_alternating_eq_zpowers (σ : Equiv.Perm (Fin 3)) :
    σ ∈ alternatingGroup (Fin 3) →
      σ = 1 ∨ σ = cycleRight 3 ∨ σ = cycleRight 3 ^ 2 := by
  rw [Equiv.Perm.mem_alternatingGroup]
  revert σ
  decide

private lemma perm_fin4_quad_pos_eq_zpowers (σ : Equiv.Perm (Fin 4)) :
    (∀ i j k : Fin 4, i < j → j < k →
      0 < intDet3 (quadZ (σ⁻¹ i)) (quadZ (σ⁻¹ j)) (quadZ (σ⁻¹ k))) →
      σ = 1 ∨ σ = cycleRight 4 ∨ σ = cycleRight 4 ^ 2 ∨ σ = cycleRight 4 ^ 3 := by
  revert σ
  decide

private lemma det_borderedVertexMatrix_two (y : Fin 3 → Pt 2) :
    (Affine.Simplex.borderedVertexMatrix y).det =
      (y 1 0 - y 0 0) * (y 2 1 - y 0 1) - (y 1 1 - y 0 1) * (y 2 0 - y 0 0) := by
  rw [Matrix.det_fin_three]
  have h0 (c : Fin 3) : Affine.Simplex.borderedVertexMatrix y 0 c = 1 :=
    Affine.Simplex.borderedVertexMatrix_zero_apply y c
  have h1 (c : Fin 3) : Affine.Simplex.borderedVertexMatrix y 1 c = y c 0 :=
    Affine.Simplex.borderedVertexMatrix_succ_apply y 0 c
  have h2 (c : Fin 3) : Affine.Simplex.borderedVertexMatrix y 2 c = y c 1 :=
    Affine.Simplex.borderedVertexMatrix_succ_apply y 1 c
  simp only [h0, h1, h2]
  ring

private lemma posMatStab_two_four_eq_zpowers :
    posMatStab 2 4 = Subgroup.zpowers (cycleRight 4) := by
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr ?_)
  · intro σ hσ
    have hquad : IsPositiveMatrix quadPt := isPositiveMatrix_iff.mpr fun f ↦ by
      rw [det_borderedVertexMatrix_two]
      have h01 : f 0 < f 1 := f.lt_iff_lt.mpr (by decide)
      have h12 : f 1 < f 2 := f.lt_iff_lt.mpr (by decide)
      have hdec : ∀ a b c : Fin 4, a < b → b < c →
          0 < intDet3 (quadZ a) (quadZ b) (quadZ c) := by decide
      have hint : (0 : ℝ) < (intDet3 (quadZ (f 0)) (quadZ (f 1)) (quadZ (f 2)) : ℤ) := by
        exact_mod_cast hdec (f 0) (f 1) (f 2) h01 h12
      simpa only [intDet3, quadPt, Int.cast_sub, Int.cast_mul, Function.comp_apply] using hint
    have hp := isPositiveMatrix_iff.mp ((mem_posMatStab_iff.mp hσ) quadPt hquad)
    have hcond : ∀ i j k : Fin 4, i < j → j < k →
        0 < intDet3 (quadZ (σ⁻¹ i)) (quadZ (σ⁻¹ j)) (quadZ (σ⁻¹ k)) := fun i j k hij hjk ↦ by
      let f : Fin 3 ↪o Fin 4 := OrderEmbedding.ofStrictMono ![i, j, k]
        (fun a b hab ↦ match a, b with
          | 0, 1 => hij
          | 1, 2 => hjk
          | 0, 2 => hij.trans hjk
          | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 => absurd hab (by decide))
      have hpf := hp f
      rw [det_borderedVertexMatrix_two] at hpf
      have hcast : ((intDet3 (quadZ (σ⁻¹ i)) (quadZ (σ⁻¹ j)) (quadZ (σ⁻¹ k)) : ℤ) : ℝ) =
          (permPts σ quadPt (f 1) 0 - permPts σ quadPt (f 0) 0) *
            (permPts σ quadPt (f 2) 1 - permPts σ quadPt (f 0) 1) -
          (permPts σ quadPt (f 1) 1 - permPts σ quadPt (f 0) 1) *
            (permPts σ quadPt (f 2) 0 - permPts σ quadPt (f 0) 0) := by
        simp only [intDet3, permPts_apply, quadPt, Int.cast_sub, Int.cast_mul]; rfl
      dsimp only [Function.comp_apply] at hpf
      rw [← hcast] at hpf
      exact Int.cast_pos.mp hpf
    rcases perm_fin4_quad_pos_eq_zpowers σ hcond with rfl | rfl | rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _
    · exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) 2
    · exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) 3
  · rw [cycleRight_eq_finRotate, mem_posMatStab_iff]
    intro x hx
    exact isPositiveMatrix_iff.mpr (isPositive_permPts_finRotate_of_even (by decide) (by decide)
      (isPositiveMatrix_iff.mp hx))

/-- **2D invariant algebra (L658)**: `Inv^2 = LoopClosureInv^2`. -/
theorem invWordsAll_two_eq_loopClosureInv : invWordsAll 2 = loopClosureInv 2 := by
  have hev : invWordsGeq 2 = loopClosureInv 2 := by
    have h := prop_inv_loopclosure_timerev (d := 2) (by decide)
    simpa only [show ¬ Even (2 / 2) by decide, ↓reduceIte] using h
  refine le_antisymm ?_ ?_
  · rw [invWordsAll_eq_inf, hev]
    exact inf_le_right
  · intro w hw
    rw [invWordsAll_eq_inf, hev]
    refine ⟨⟨?_, ?_⟩, hw⟩
    · change w ∈ invWords 2 (2 + 1) (posMatStab 2 (2 + 1))
      rw [posMatStab_simplex_eq_alternating 2, mem_invWords_iff (by decide : 1 ≤ 2 + 1)]
      intro σ hσ x
      have hw3 := (mem_invWords_iff (by decide : 1 ≤ 3) _ w).mp
        ((mem_loopClosureInv_iff_forall_cycleRight 2 w).mp hw 3 (by decide))
      rcases perm_fin3_alternating_eq_zpowers σ hσ with rfl | rfl | rfl
      · simp
      · exact hw3 (cycleRight 3) (Subgroup.mem_zpowers _) x
      · exact hw3 (cycleRight 3 ^ 2) (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) 2) x
    · rw [posMatStab_two_four_eq_zpowers]
      exact (mem_loopClosureInv_iff_forall_cycleRight 2 w).mp hw 4 (by decide)

/-- `signedVol3 • signedVol3` lies in `Inv^3_{≥ 6} ∩ I(PL^3_5) ⊂ Inv^3` (Example L585–604). -/
theorem signedVol3_mul_signedVol3_mem_invWordsAll :
    concatWords signedVol3 signedVol3 ∈ invWordsGeq 3 ∧
    concatWords signedVol3 signedVol3 ∈ plIdeal 3 5 ∧
    concatWords signedVol3 signedVol3 ∈ invWordsAll 3 := by
  have hgeq : concatWords signedVol3 signedVol3 ∈ invWordsGeq 3 := by
    rw [prop_inv_geq3_odd (by decide : Odd 3), ite_eq_left (by decide : Even ((3 + 1) / 2))]
    exact signedVol3_mul_signedVol3_mem_timeRevInv
  have hpl := signedVol3_mul_signedVol3_mem_plIdeal
  have hall : concatWords signedVol3 signedVol3 ∈ invWordsAll 3 := by
    have hsub := plIdeal_d_add_two_subset_invWords 3 hpl
    rw [invWordsAll_eq_inf]
    exact ⟨⟨hsub.1, hsub.2⟩, hgeq⟩
  exact ⟨hgeq, hpl, hall⟩

/-- `deg6_2d_word ∈ Inv^2` (L659–667). -/
theorem deg6_2d_word_mem_invWordsAll : deg6_2d_word ∈ invWordsAll 2 :=
  invWordsAll_two_eq_loopClosureInv ▸ deg6_2d_word_mem_loopClosureInv

/-- No nonzero linear combination of `deg7_4d_generators` lies in `Inv^4_{≥ 7}` or `Inv^4`
(L688). -/
theorem deg7_4d_no_nonzero_comb_mem_invWordsAll (c : Fin 8 → ℝ)
    (hc : (∑ r : Fin 8, c r • deg7_4d_generators r) ∈ invWordsAll 4) : c = 0 := by
  have hgeq : (∑ r : Fin 8, c r • deg7_4d_generators r) ∈ invWordsGeq 4 := by
    rw [invWordsAll_eq_inf] at hc; exact hc.2
  have hev := prop_inv_loopclosure_timerev (d := 4) (by decide)
  rw [ite_eq_left (by decide : Even (4 / 2))] at hev
  rw [hev] at hgeq
  exact deg7_4d_no_nonzero_comb_mem_loopClosureInv c hgeq.1

/-- Equivalence relation `~` on `(ℝ^d)^n` (`n ≥ d + 1`) induced by `Inv^d` (L694–695). -/
def pathVolEquiv (d : ℕ)
    (x y : Σ n : {n : ℕ // d + 1 ≤ n}, Fin n.1 → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ w ∈ invWordsAll d, plSig (by have := x.1.2; omega : 1 ≤ x.1.1) x.2 w.ofShuffle =
    plSig (by have := y.1.2; omega : 1 ≤ y.1.1) y.2 w.ofShuffle

/-- Membership/application unfolding for `pathVolEquiv d`. -/
@[simp] theorem pathVolEquiv_iff (d : ℕ)
    (x y : Σ n : {n : ℕ // d + 1 ≤ n}, Fin n.1 → EuclideanSpace ℝ (Fin d)) :
    pathVolEquiv d x y ↔ ∀ w ∈ invWordsAll d,
      plSig (by have := x.1.2; omega : 1 ≤ x.1.1) x.2 w.ofShuffle =
        plSig (by have := y.1.2; omega : 1 ≤ y.1.1) y.2 w.ofShuffle := Iff.rfl

/-- `pathVolEquiv d` is an equivalence relation. -/
theorem equivalence_pathVolEquiv (d : ℕ) : Equivalence (pathVolEquiv d) :=
  ⟨fun _ _ _ ↦ rfl, fun h w hw ↦ (h w hw).symm,
    fun hxy hyz w hw ↦ (hxy w hw).trans (hyz w hw)⟩

/-- Permutation by `σ ∈ C^d_n` preserves `pathVolEquiv d` (L696). -/
theorem pathVolEquiv_permPts {d n : ℕ} (hn : d + 1 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ posMatStab d n) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    pathVolEquiv d ⟨⟨n, hn⟩, permPts σ x⟩ ⟨⟨n, hn⟩, x⟩ := fun w hw ↦
  (mem_invWords_iff (by omega : 1 ≤ n) (posMatStab d n) w).mp
    ((mem_invWordsAll_iff d w).mp hw n hn) σ hσ x

/-- Constant translation `x ↦ x + c` preserves `pathVolEquiv d` (L696). -/
theorem pathVolEquiv_add_const {d n : ℕ} (hn : d + 1 ≤ n) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin d)) :
    pathVolEquiv d ⟨⟨n, hn⟩, fun i ↦ x i + c⟩ ⟨⟨n, hn⟩, x⟩ := fun w _ ↦ by
  rw [← aeval_sigPolyHom (by omega : 1 ≤ n), ← aeval_sigPolyHom (by omega : 1 ≤ n)]
  exact sigPolyHom_translation_invariant d (by omega : 1 ≤ n) w x c

/-- Omitting an interior collinear / affine-combination vertex
`x_i = (1 - t) x_{i-1} + t x_{i+1}` (`t : ℝ`) preserves `pathVolEquiv d` (L696). -/
theorem pathVolEquiv_remove_convex_comb {d m : ℕ} (hm : d + 1 ≤ m + 1)
    (x : Fin (m + 2) → EuclideanSpace ℝ (Fin d)) {i : Fin (m + 2)}
    (hi0 : 0 < i.1) (hil : i.1 < m + 1) {t : ℝ}
    (hcol : x i = (1 - t) • x ⟨i.1 - 1, by omega⟩ + t • x ⟨i.1 + 1, by omega⟩) :
    pathVolEquiv d ⟨⟨m + 2, by omega⟩, x⟩ ⟨⟨m + 1, hm⟩, x ∘ i.succAbove⟩ := fun w _ ↦ by
  have hm1 : 1 ≤ m := by omega
  let i' : Fin m := ⟨i.1 - 1, by omega⟩
  have hi_eq : i'.succ.castSucc = i := Fin.ext (by dsimp [i']; omega)
  have hupd : Function.update x i'.succ.castSucc
      (AffineMap.lineMap (x i'.castSucc.castSucc) (x i'.succ.succ) t) = x := by
    rw [hi_eq]
    refine Function.update_eq_self_iff.mpr ?_
    have h0 : i'.castSucc.castSucc = ⟨i.1 - 1, by omega⟩ := Fin.ext rfl
    have h1 : i'.succ.succ = ⟨i.1 + 1, by omega⟩ := Fin.ext (by dsimp [i']; omega)
    rw [h0, h1, hcol, AffineMap.lineMap_apply_module']
    module
  have hrem : i'.succ.castSucc.removeNth x = x ∘ i.succAbove := by
    rw [hi_eq]; rfl
  have hcol_inv := sigPolyHom_collinear_invariant d hm1 i' t w x
  rw [hupd, hrem] at hcol_inv
  rw [← aeval_sigPolyHom (by omega : 1 ≤ m + 2),
    ← aeval_sigPolyHom (by omega : 1 ≤ m + 1), hcol_inv]

/-- Conditional consequence of `conj:only vol for d+2` (L697): any two `(d + 2)`-vertex
configurations with the same signed volume are equivalent under `pathVolEquiv d`. -/
theorem pathVolEquiv_of_conjOnlyVolForDPlusTwo {d : ℕ} (hconj : ConjOnlyVolForDPlusTwo d)
    {x y : Fin (d + 2) → EuclideanSpace ℝ (Fin d)}
    (hvol : plSig (by omega : 1 ≤ d + 2) x (signedVolWord d).ofShuffle =
      plSig (by omega : 1 ≤ d + 2) y (signedVolWord d).ofShuffle) :
    pathVolEquiv d ⟨⟨d + 2, by omega⟩, x⟩ ⟨⟨d + 2, by omega⟩, y⟩ := by
  intro w hw
  have hw_d2 : w ∈ invWords d (d + 2) (posMatStab d (d + 2)) :=
    (mem_invWordsAll_iff d w).mp hw (d + 2) (by omega)
  have himg : sigPolyHom d (d + 2) w ∈
      Algebra.adjoin ℝ {sigPolyHom d (d + 2) (signedVolWord d)} := by
    rw [← hconj]; exact ⟨w, hw_d2, rfl⟩
  rw [Algebra.adjoin_singleton_eq_range_aeval] at himg
  obtain ⟨P, hP⟩ := himg
  have hP' : Polynomial.aeval (sigPolyHom d (d + 2) (signedVolWord d)) P =
      sigPolyHom d (d + 2) w := hP
  rw [← aeval_sigPolyHom (by omega : 1 ≤ d + 2),
    ← aeval_sigPolyHom (by omega : 1 ≤ d + 2), ← hP',
    ← Polynomial.aeval_algHom_apply (MvPolynomial.aeval _),
    ← Polynomial.aeval_algHom_apply (MvPolynomial.aeval _),
    aeval_sigPolyHom (by omega : 1 ≤ d + 2),
    aeval_sigPolyHom (by omega : 1 ≤ d + 2), hvol]

/-- Orthogonal Reynolds projection commutes with `permPolyEquiv d n σ` (L708–711). -/
theorem permPolyEquiv_orthogonalReynolds (d n : ℕ) (σ : Equiv.Perm (Fin n))
    (P : MvPolynomial (Fin n × Fin d) ℝ) :
    permPolyEquiv d n σ (orthogonalReynolds d n P) =
      orthogonalReynolds d n (permPolyEquiv d n σ P) := by
  refine MvPolynomial.funext fun z ↦ ?_
  let x : Fin n → Pt d := fun i ↦ WithLp.toLp 2 fun j ↦ z (i, j)
  have hx : (fun p : Fin n × Fin d ↦ x p.1 p.2) = z := funext fun _ ↦ rfl
  simp only [← MvPolynomial.aeval_eq_eval, ← hx]
  rw [aeval_permPolyEquiv, aeval_orthogonalReynolds, aeval_orthogonalReynolds]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun A ↦ ?_)
  dsimp only
  rw [aeval_permPolyEquiv d n σ (fun i ↦ A (x i))]
  simp only [permPts_apply]

/-- `orthogonalReynolds d n` preserves `(invWords d n G).map (sigPolyHom d n)` (L708–711). -/
theorem orthogonalReynolds_mem_invWords_image (d n : ℕ) (G : Subgroup (Equiv.Perm (Fin n)))
    {P : MvPolynomial (Fin n × Fin d) ℝ}
    (hP : P ∈ (invWords d n G).map (sigPolyHom d n)) :
    orthogonalReynolds d n P ∈ (invWords d n G).map (sigPolyHom d n) := by
  obtain ⟨w, hw, rfl⟩ := hP
  have hsig : orthogonalReynolds d n (sigPolyHom d n w) ∈ sigPolyRing d n :=
    orthogonalReynolds_mem_sigPolyRing d n ((mem_sigPolyRing_iff d n _).mpr ⟨w, rfl⟩)
  obtain ⟨w', hw'⟩ := (mem_sigPolyRing_iff d n _).mp hsig
  refine ⟨w', ?_, hw'⟩
  change w ∈ invWords d n G at hw
  change w' ∈ invWords d n G
  rw [mem_invWords_iff_permPolyEquiv] at hw ⊢
  intro σ hσ
  rw [hw', permPolyEquiv_orthogonalReynolds, hw σ hσ]

/-- Simultaneous invariant subalgebra for the full symmetric groups `S_n` (`n ≥ 1`) (L720). -/
noncomputable def invWordsFull (d : ℕ) :
    Subalgebra ℝ (TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) where
  carrier := {w | ∀ n : ℕ, 1 ≤ n → w ∈ invWords d n ⊤}
  mul_mem' ha hb n hn := (invWords d n ⊤).mul_mem (ha n hn) (hb n hn)
  one_mem' n _ := (invWords d n ⊤).one_mem
  add_mem' ha hb n hn := (invWords d n ⊤).add_mem (ha n hn) (hb n hn)
  zero_mem' n _ := (invWords d n ⊤).zero_mem
  algebraMap_mem' r n _ := (invWords d n ⊤).algebraMap_mem r

private def dblIdx (m : ℕ) (i : Fin (2 * m + 1)) : Fin (m + 1) := ⟨i.1 / 2, by omega⟩

private lemma monotone_dblIdx (m : ℕ) : Monotone (dblIdx m) := fun _ _ h ↦
  Fin.le_def.mpr (Nat.div_le_div_right h)

private lemma surjective_dblIdx (m : ℕ) : Function.Surjective (dblIdx m) := fun j ↦
  ⟨⟨2 * j.1, by omega⟩, Fin.ext (by dsimp [dblIdx]; omega)⟩

private def palIdx (m : ℕ) (i : Fin (2 * m + 1)) : Fin (m + 1) :=
  if h : i.1 ≤ m then ⟨i.1, by omega⟩ else ⟨2 * m - i.1, by omega⟩

private def palToDbl (m : ℕ) (i : Fin (2 * m + 1)) : Fin (2 * m + 1) :=
  if h : i.1 ≤ m then (if h' : i.1 = m then ⟨2 * m, by omega⟩ else ⟨2 * i.1, by omega⟩)
  else ⟨2 * (2 * m - i.1) + 1, by omega⟩

private lemma palToDbl_injective (m : ℕ) : Function.Injective (palToDbl m) := by
  intro a b hab
  have hval : (palToDbl m a).1 = (palToDbl m b).1 := congrArg Fin.val hab
  have hf (x : Fin (2 * m + 1)) : (palToDbl m x).1 =
      if x.1 ≤ m then (if x.1 = m then 2 * m else 2 * x.1) else 2 * (2 * m - x.1) + 1 := by
    dsimp only [palToDbl]; split_ifs <;> rfl
  rw [hf a, hf b] at hval
  ext; split_ifs at hval <;> omega

private lemma dblIdx_palToDbl (m : ℕ) (i : Fin (2 * m + 1)) :
    dblIdx m (palToDbl m i) = palIdx m i := by
  dsimp only [dblIdx, palToDbl, palIdx]
  split_ifs <;> ext <;> dsimp <;> omega

private lemma toConv_polygonalSignature_palindrome {d : ℕ} :
    ∀ (m : ℕ) (y : Fin (m + 1) → Pt d),
      WithConv.toConv (polygonalSignature (y ∘ palIdx m)) = 1
  | 0, _ => by
    rw [toConv_polygonalSignature_eq_listProd, List.ofFn_zero, List.prod_nil]
  | m + 1, y => by
    have ih := toConv_polygonalSignature_palindrome m (Fin.tail y)
    let f : Fin (2 * m + 2) → Pt d := Fin.snoc ((Fin.tail y) ∘ palIdx m) (y 0)
    let g : Fin (2 * (m + 1) + 1) → Pt d := Fin.cons (y 0) f
    have hcomp : y ∘ palIdx (m + 1) = g := by
      ext i r
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp [g, palIdx]
      · dsimp only [g]; rw [Fin.cons_succ]
        refine Fin.lastCases ?_ (fun k ↦ ?_) j
        · have hsn : f (Fin.last (Nat.mul 2 m + 1)) = y 0 := Fin.snoc_last _ _
          rw [hsn]
          have hpal : palIdx (m + 1) (Fin.last (2 * m + 1) : Fin (2 * (m + 1))).succ = 0 := by
            dsimp only [palIdx]
            have hval : ((Fin.last (2 * m + 1) : Fin (2 * (m + 1))).succ : ℕ) = 2 * m + 2 := rfl
            rw [dite_eq_right (by rw [hval]; omega)]
            exact Fin.ext (by simp only [Fin.val_zero, Fin.val_succ, Fin.val_last]; omega)
          exact congrArg (fun a ↦ y a r) hpal
        · simp only [f, Fin.snoc_castSucc]
          have hklt : k.1 < 2 * m + 1 := k.isLt
          have hsucc_val : ((k.castSucc : Fin (2 * (m + 1))).succ : ℕ) = k.1 + 1 := rfl
          by_cases hk : k.1 ≤ m
          · have h1 : palIdx (m + 1) (k.castSucc : Fin (2 * (m + 1))).succ =
                ⟨k.1 + 1, by omega⟩ := by
              dsimp only [palIdx]
              rw [dite_eq_left (by rw [hsucc_val]; omega)]
              exact Fin.ext hsucc_val
            have h2 : palIdx m k = ⟨k.1, by omega⟩ := by
              dsimp only [palIdx]
              rw [dite_eq_left hk]
            simp only [Function.comp_apply, Fin.tail_def, h1, h2]
            rfl
          · have h1 : palIdx (m + 1) (k.castSucc : Fin (2 * (m + 1))).succ =
                ⟨2 * (m + 1) - (k.1 + 1), by omega⟩ := by
              dsimp only [palIdx]
              rw [dite_eq_right (by rw [hsucc_val]; omega)]
              exact Fin.ext (by dsimp only; rw [hsucc_val])
            have h2 : palIdx m k = ⟨2 * m - k.1, by omega⟩ := by
              dsimp only [palIdx]
              rw [dite_eq_right hk]
            simp only [Function.comp_apply, Fin.tail_def, h1, h2]
            exact congrArg (fun a ↦ y a r) (Fin.ext (by dsimp; omega))
    have h0 : g (0 : Fin (2 * (m + 1))).castSucc = y 0 := by simp [g, Fin.castSucc_zero]
    have h1 : g (0 : Fin (2 * (m + 1))).succ = y 1 := by
      change f 0 = y 1
      change (Fin.tail y ∘ palIdx m) 0 = y 1
      simp only [Function.comp_apply, palIdx, Fin.val_zero, Nat.zero_le, ↓reduceDIte,
        Fin.tail_def]
      rfl
    have hsplit : WithConv.toConv (polygonalSignature (y ∘ palIdx (m + 1))) =
        WithConv.toConv (pathSignature (AffineMap.lineMap (y 0) (y 1)) 0 1) *
          (WithConv.toConv (polygonalSignature (Fin.tail y ∘ palIdx m)) *
          WithConv.toConv (pathSignature (AffineMap.lineMap (y 1) (y 0)) 0 1)) := by
      rw [hcomp, toConv_polygonalSignature_eq_listProd, List.ofFn_succ, List.prod_cons, h0, h1]
      congr 1
      change (List.ofFn fun i : Fin (2 * m + 1) ↦
        WithConv.toConv (pathSignature (AffineMap.lineMap (f i.castSucc) (f i.succ)) 0 1)).prod =
        _
      rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_cons, List.prod_nil,
        mul_one]
      congr 1
      · rw [toConv_polygonalSignature_eq_listProd]
        congr 2; funext i
        rw [show f i.castSucc.castSucc = (Fin.tail y ∘ palIdx m) i.castSucc from
              Fin.snoc_castSucc _ _ _,
          show f i.castSucc.succ = (Fin.tail y ∘ palIdx m) i.succ by
            rw [← Fin.castSucc_succ]; exact Fin.snoc_castSucc _ _ _]
      · rw [show f (Fin.last (2 * m)).castSucc = (Fin.tail y ∘ palIdx m) (Fin.last (2 * m)) from
            Fin.snoc_castSucc _ _ _,
          show f (Fin.last (2 * m)).succ = y 0 from by rw [Fin.succ_last]; exact Fin.snoc_last _ _,
          show (Fin.tail y ∘ palIdx m) (Fin.last (2 * m)) = y 1 from by
            simp only [Function.comp_apply, palIdx, Fin.tail_def, Fin.val_last]
            split_ifs with h
            · refine congrArg y (Fin.ext ?_)
              simp only [Fin.val_succ, Fin.val_one]
              omega
            · refine congrArg y (Fin.ext ?_)
              simp only [Fin.val_succ, Fin.val_one]
              omega]
    rw [hsplit, ih, one_mul]
    exact toConv_pathSignature_lineMap_pair (y 0) (y 1)

/-- **`invWordsFull d = ⊥` (L720–722)**: any element invariant under all symmetric groups `S_n`
(`n ≥ 1`) is a scalar multiple of `1` (hence `0` if its counit/constant term vanishes). -/
theorem invWords_full_perm_eq_bot (d : ℕ) : invWordsFull d = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro w hw
  have hconst : w = (TauCeti.TensorWords.counit ℝ _ w.ofShuffle) • 1 := by
    refine ShuffleTensorWords.ext (PathSignature.eq_of_forall_polygonalSignature_eq fun m x ↦ ?_)
    have hmono : polygonalSignature (x ∘ dblIdx m) w.ofShuffle = polygonalSignature x w.ofShuffle :=
      polygonalSignature_comp_monotone_surjective (2 * m) m x (dblIdx m)
        (monotone_dblIdx m) (surjective_dblIdx m) w.ofShuffle
    let e : Equiv.Perm (Fin (2 * m + 1)) :=
      (Equiv.ofBijective (palToDbl m)
        ((Finite.injective_iff_bijective).mp (palToDbl_injective m))).symm
    have hpal : permPts e (x ∘ dblIdx m) = x ∘ palIdx m := by
      ext i r
      simp only [permPts_apply, Function.comp_apply]
      have he : e⁻¹ i = palToDbl m i := rfl
      rw [he, dblIdx_palToDbl]
    have hinv := (mem_invWords_iff (by omega : 1 ≤ 2 * m + 1) ⊤ w).mp
      (hw (2 * m + 1) (by omega)) e trivial (x ∘ dblIdx m)
    have hpal_eq : plSig (by omega : 1 ≤ 2 * m + 1) (x ∘ palIdx m) w.ofShuffle =
        polygonalSignature (x ∘ palIdx m) w.ofShuffle := by rw [plSig_def]; rfl
    have hdbl_eq : plSig (by omega : 1 ≤ 2 * m + 1) (x ∘ dblIdx m) w.ofShuffle =
        polygonalSignature (x ∘ dblIdx m) w.ofShuffle := by rw [plSig_def]; rfl
    rw [hpal, hpal_eq, hdbl_eq] at hinv
    have hpal_one := LinearMap.congr_fun
      (congrArg WithConv.ofConv (toConv_polygonalSignature_palindrome m x)) w.ofShuffle
    rw [WithConv.ofConv_toConv, LinearMap.convOne_def, WithConv.ofConv_toConv,
      LinearMap.comp_apply, Algebra.linearMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      TensorWords.counit_eq_counit] at hpal_one
    have hc : polygonalSignature x w.ofShuffle = TauCeti.TensorWords.counit ℝ _ w.ofShuffle := by
      rw [← hmono, ← hinv]
      exact hpal_one
    rw [hc, TauCeti.ShuffleTensorWords.ofShuffle_smul, TauCeti.ShuffleTensorWords.ofShuffle_one,
      map_smul, smul_eq_mul, PathSignature.polygonalSignature_def,
      PathSignature.pathSignature_one, mul_one]
  rw [hconst, ← Algebra.algebraMap_eq_smul_one]
  exact (⊥ : Subalgebra ℝ (STW d)).algebraMap_mem _

/-- Reduced form of `invWords_full_perm_eq_bot` (L721–722): every reduced `S_n`-invariant
element vanishes. -/
theorem eq_zero_of_mem_invWordsFull_counit_zero {d : ℕ}
    {w : TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))}
    (hw : w ∈ invWordsFull d)
    (hc : TauCeti.TensorWords.counit ℝ _ w.ofShuffle = 0) : w = 0 := by
  have hbot : w ∈ (⊥ : Subalgebra ℝ (STW d)) := invWords_full_perm_eq_bot d ▸ hw
  obtain ⟨r, rfl⟩ := Algebra.mem_bot.mp hbot
  have hr : r = 0 := by
    simpa [TauCeti.ShuffleTensorWords.ofShuffle_algebraMap, Algebra.algebraMap_eq_smul_one,
      TauCeti.TensorWords.counit_one] using hc
  subst hr; simp

/-- Simultaneous invariants under `ℤ / n` equal `LoopClosureInv^d` (L728). -/
noncomputable def invWordsCycleRight (d : ℕ) :
    Subalgebra ℝ (TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) where
  carrier := {w | ∀ n : ℕ, 1 ≤ n → w ∈ invWords d n (Subgroup.zpowers (cycleRight n))}
  mul_mem' ha hb n hn := (invWords d n _).mul_mem (ha n hn) (hb n hn)
  one_mem' n _ := (invWords d n _).one_mem
  add_mem' ha hb n hn := (invWords d n _).add_mem (ha n hn) (hb n hn)
  zero_mem' n _ := (invWords d n _).zero_mem
  algebraMap_mem' r n _ := (invWords d n _).algebraMap_mem r

/-- Cyclic-rotation invariants `invWordsCycleRight d` agree with `loopClosureInv d` (L728). -/
theorem invWords_cycleRight_eq_loopClosureInv (d : ℕ) :
    invWordsCycleRight d = loopClosureInv d := by
  ext w; exact (mem_loopClosureInv_iff_forall_cycleRight d w).symm

/-- Simultaneous invariants under `𝔻_n = ⟨cycleRight n, Fin.revPerm⟩` equal
`LoopClosureInv^d ⊓ TimeRevInv^d` (L729). -/
noncomputable def invWordsDihedral (d : ℕ) :
    Subalgebra ℝ (TauCeti.ShuffleTensorWords ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin d)))) where
  carrier := {w | ∀ n : ℕ, 1 ≤ n →
    w ∈ invWords d n (Subgroup.closure {cycleRight n, Fin.revPerm})}
  mul_mem' ha hb n hn := (invWords d n _).mul_mem (ha n hn) (hb n hn)
  one_mem' n _ := (invWords d n _).one_mem
  add_mem' ha hb n hn := (invWords d n _).add_mem (ha n hn) (hb n hn)
  zero_mem' n _ := (invWords d n _).zero_mem
  algebraMap_mem' r n _ := (invWords d n _).algebraMap_mem r

/-- Dihedral invariants `invWordsDihedral d` equal `loopClosureInv d ⊓ timeRevInv d` (L729). -/
theorem invWords_dihedral_eq (d : ℕ) :
    invWordsDihedral d = loopClosureInv d ⊓ timeRevInv d := by
  ext w
  rw [show w ∈ loopClosureInv d ⊓ timeRevInv d ↔
      w ∈ loopClosureInv d ∧ w ∈ timeRevInv d from Iff.rfl,
    ← invWords_cycleRight_eq_loopClosureInv, mem_timeRevInv_iff_forall_plSig_rev]
  constructor
  · intro hw
    refine ⟨fun n hn ↦ ?_, fun n hn x ↦ ?_⟩
    · refine invWords_antitone d n (Subgroup.zpowers_le.mpr ?_) (hw n hn)
      exact Subgroup.subset_closure (Set.mem_insert _ _)
    · have hrev : (Fin.revPerm : Equiv.Perm (Fin n)) ∈
          Subgroup.closure ({cycleRight n, Fin.revPerm} : Set (Equiv.Perm (Fin n))) :=
        Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hinv : (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ = Fin.revPerm :=
        inv_eq_of_mul_eq_one_left (Equiv.Perm.ext Fin.rev_rev)
      have hrev_eq : permPts (Fin.revPerm : Equiv.Perm (Fin n)) x = x ∘ Fin.rev :=
        funext fun i ↦ by rw [permPts_apply, hinv]; rfl
      simpa only [hrev_eq] using (mem_invWords_iff hn _ w).mp (hw n hn) Fin.revPerm hrev x
  · rintro ⟨hcyc, hrev⟩ n hn
    rw [mem_invWords_iff hn]
    intro σ hσ
    induction hσ using Subgroup.closure_induction with
    | mem g hg =>
      rcases hg with rfl | rfl
      · exact (mem_invWords_iff hn _ w).mp (hcyc n hn) (cycleRight n) (Subgroup.mem_zpowers _)
      · intro x
        have hinv : (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ = Fin.revPerm :=
          inv_eq_of_mul_eq_one_left (Equiv.Perm.ext Fin.rev_rev)
        have hrev_eq : permPts (Fin.revPerm : Equiv.Perm (Fin n)) x = x ∘ Fin.rev :=
          funext fun i ↦ by rw [permPts_apply, hinv]; rfl
        rw [hrev_eq]
        exact hrev n hn x
    | one => intro x; simp
    | mul a b _ _ ha hb => intro x; rw [permPts_mul, ha, hb]
    | inv a _ ha => intro x; simpa only [permPts_permPts_inv] using (ha (permPts a⁻¹ x)).symm

end Outlook

end Papers.arxiv_2412_11283
