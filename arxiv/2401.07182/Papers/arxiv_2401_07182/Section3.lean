module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ualbai Umirbaev, "Erroneous proofs of the
   wildness of some automorphisms of free metabelian Lie algebras", arXiv:2401.07182 (v1),
   https://arxiv.org/abs/2401.07182. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.FreeMetabelian.CyclicTrace
public import PaperLib.Algebra.Lie.FreeMetabelian.Defs
public import PaperLib.Algebra.Lie.FreeMetabelian.FoxDeriv
public import PaperLib.Algebra.Lie.FreeMetabelian.FreeLieJacobian
public import PaperLib.Algebra.Lie.FreeMetabelian.Jacobian
public import PaperLib.Algebra.Lie.FreeMetabelian.Shmelkin
public import PaperLib.Algebra.Lie.FreeMetabelian.Tame
public import PaperLib.Algebra.Lie.FreeMetabelian.TraceObstruction
public import Papers.arxiv_2401_07182.Section3Witness
public import Papers.arxiv_2401_07182.Section3Obstruction

/-!
# Section 3: On the Paper by Özkurt and Ekici

This module completes the formalization of Section 3 ("On the paper by Özkurt and Ekici",
`main.tex` lines 424–483) of Ualbai Umirbaev, *Erroneous proofs of
the wildness of some automorphisms of free metabelian Lie algebras* (`arXiv:2401.07182v1`):

* **Unified tame approximation (`main.tex:455-460`)**: `exists_tame_approx_ozkurtEkiciPsi` shows
  that for every field `K` and `4 ≤ n` with `5 ≤ n ∨ ¬ CharP K 3`, there exists a tame automorphism
  `φ̄ ∈ TAut(Mₙ) ∩ IAut₃(Mₙ)` with `φ̄⁻¹ * ψ ∈ IAut₄(Mₙ)`.
* **Characteristic-`3` rank-`4` obstruction**:
  `not_exists_tame_approx_ozkurtEkiciPsi_fin_four_char_three` proves that over any field `K` with
  `CharP K 3`, **no** `φ̄ ∈ TAut(M₄)` satisfies `φ̄⁻¹ * ψ ∈ IAut₄(M₄)`, identifying the exact
  `(n = 4, CharP K 3)` exception to the unqualified invocation of `[BD93-2]` at `main.tex:455`.
* **Free Lie lift and Bryant–Drensky trace contradiction (`main.tex:461-482`)**:
  `exists_freeLie_lift_ozkurtEkiciApprox`, `ozkurtEkici_trace_in_commutatorSubspace`,
  `ozkurtEkici_sum_leftFoxDeriv_v_not_mem_commutatorSubspace`, and
  `exists_ozkurtEkici_trace_counterexample` lift `φ̄` to `φ ∈ TAut(Lₙ) ∩ IAut₃(Lₙ)` and apply
  Bryant–Drensky's trace theorem (`[BD93-1, Theorem 3.7]`) together with cyclic-word exclusion to
  refute the final step of `[OE, Theorem 4.1]`.

## Main declarations

* `Papers.arxiv_2401_07182.exists_tame_approx_ozkurtEkiciPsi`
* `Papers.arxiv_2401_07182.not_exists_tame_approx_ozkurtEkiciPsi_fin_four_char_three`
  (in `Section3Obstruction`)
* `Papers.arxiv_2401_07182.exists_freeLie_lift_ozkurtEkiciApprox`
* `Papers.arxiv_2401_07182.ozkurtEkici_trace_in_commutatorSubspace`
* `Papers.arxiv_2401_07182.ozkurtEkici_sum_leftFoxDeriv_v_not_mem_commutatorSubspace`
* `Papers.arxiv_2401_07182.exists_ozkurtEkici_trace_counterexample`

## Source correspondence

In `main.tex` (`arXiv:2401.07182v1`, lines 424–483):
* Lines 429–454 (`ψ` and `IAut` filtration): `ozkurtEkiciPsi`, `ozkurtEkiciPsi_apply_zero`,
  `ozkurtEkiciPsi_apply_ne_zero`, `ozkurtEkiciPsi_mem_IAut_three` (in `Section3Witness`).
* Lines 455–460 (`φ̄ ∈ TAut(Mₙ) ∩ IAut₃(Mₙ)` with `φ̄⁻¹ ψ ∈ IAut₄(Mₙ)`):
  `exists_tame_approx_ozkurtEkiciPsi_of_five_le`,
  `exists_tame_approx_ozkurtEkiciPsi_fin_four_of_isUnit_three` (in `Section3Witness`),
  `exists_tame_approx_ozkurtEkiciPsi`, and
  `not_exists_tame_approx_ozkurtEkiciPsi_fin_four_char_three`.
* Lines 461–470 (lifting `φ̄` to `φ ∈ TAut(Lₙ)` with degree-`4` `L''_n` part `vᵢ` and tail `wᵢ`):
  `exists_freeLie_lift_ozkurtEkiciApprox`.
* Lines 471–482 (left Fox derivative trace identity via `[BD93-1, Theorem 3.7]` and refutation of
  `[OE, Theorem 4.1]`): `ozkurtEkici_trace_in_commutatorSubspace`,
  `ozkurtEkici_sum_leftFoxDeriv_v_not_mem_commutatorSubspace`,
  `exists_ozkurtEkici_trace_counterexample`.

## Formalization Notes

* At `main.tex:455`, `[BD93-2]` (R. M. Bryant and V. Drensky, *Dense subgroups of the automorphism
  groups of free algebras*, Canad. J. Math. 45 (1993), 1135–1154, proved over fields of
  characteristic `0`) is cited without characteristic restriction to obtain
  `φ̄ ∈ TAut(Mₙ) ∩ IAut₃(Mₙ)` with `φ̄⁻¹ ψ ∈ IAut₄(Mₙ)` for all `n ≥ 4`. While
  `exists_tame_approx_ozkurtEkiciPsi` establishes this whenever `5 ≤ n` (in every characteristic) or
  `¬ CharP K 3`, `not_exists_tame_approx_ozkurtEkiciPsi_fin_four_char_three` shows that it fails
  when `n = 4` and `CharP K 3`.
-/

public section

open scoped DirectSum Matrix

namespace Papers.arxiv_2401_07182

open LieAlgebra

/-! ### 1. Unified tame degree-`4` approximation theorem (`main.tex:455-460`) -/

/-- For any field `K` and `4 ≤ n` with `5 ≤ n ∨ ¬ CharP K 3`, there exists a tame automorphism
`φ̄ ∈ TAut K (Fin n) ∩ IAut K (FreeMetabelianLie K (Fin n)) 3` such that
`φ̄⁻¹ * ozkurtEkiciPsi K n hn ∈ IAut K (FreeMetabelianLie K (Fin n)) 4`. -/
theorem exists_tame_approx_ozkurtEkiciPsi (K : Type*) [Field K] (n : ℕ) (hn : 4 ≤ n)
    (hchar : 5 ≤ n ∨ ¬ CharP K 3) :
    ∃ φ_bar ∈ FreeMetabelianLie.TAut K (Fin n) ⊓
        LieEquiv.IAut K (FreeMetabelianLie K (Fin n)) 3,
      φ_bar⁻¹ * ozkurtEkiciPsi K n hn ∈
        LieEquiv.IAut K (FreeMetabelianLie K (Fin n)) 4 := by
  by_cases hn5 : 5 ≤ n
  · exact exists_tame_approx_ozkurtEkiciPsi_of_five_le K n hn5
  · have hn4 : n = 4 := by omega
    subst hn4
    have hnot3 : ¬ CharP K 3 := hchar.resolve_left hn5
    refine exists_tame_approx_ozkurtEkiciPsi_fin_four_of_isUnit_three K (Ne.isUnit ?_)
    intro h0
    have hdvd : ringChar K ∣ 3 := (ringChar.spec K 3).1 (by simpa using h0)
    rcases (by decide : Nat.Prime 3).eq_one_or_self_of_dvd _ hdvd with h1 | h3
    · have h10 : ((1 : ℕ) : K) = 0 := (ringChar.spec K 1).2 (h1 ▸ dvd_refl (ringChar K))
      simp at h10
    · exact hnot3 (h3 ▸ (inferInstance : CharP K (ringChar K)))

/-! ### 2. Free Lie lift and Bryant–Drensky trace contradiction (`main.tex:461-482`) -/

section FreeLieLiftAndTrace

private noncomputable def ozkurtEkiciFreeLieTerm (K : Type*) [CommRing K] (n : ℕ) (hn : 4 ≤ n) :
    FreeLieAlgebra K (Fin n) :=
  ⁅⁅FreeLieAlgebra.of K (⟨0, by omega⟩ : Fin n),
    ⁅FreeLieAlgebra.of K (⟨1, by omega⟩ : Fin n),
      FreeLieAlgebra.of K (⟨2, by omega⟩ : Fin n)⁆⁆,
    FreeLieAlgebra.of K (⟨3, by omega⟩ : Fin n)⁆

private lemma freeLie_of_mem_homogeneous_one {R X : Type*} [CommRing R] (x : X) :
    FreeLieAlgebra.of R x ∈ TauCeti.FreeLieAlgebra.homogeneousSubmodule R X 1 := by
  rw [TauCeti.FreeLieAlgebra.homogeneousSubmodule_one]
  exact Submodule.subset_span ⟨x, rfl⟩

private lemma ozkurtEkiciFreeLieTerm_mem_homogeneous_four (K : Type*) [CommRing K]
    (n : ℕ) (hn : 4 ≤ n) :
    ozkurtEkiciFreeLieTerm K n hn ∈ TauCeti.FreeLieAlgebra.homogeneousSubmodule K (Fin n) 4 :=
  SetLike.GradedBracket.bracket_mem
    (SetLike.GradedBracket.bracket_mem (freeLie_of_mem_homogeneous_one _)
      (SetLike.GradedBracket.bracket_mem (freeLie_of_mem_homogeneous_one _)
        (freeLie_of_mem_homogeneous_one _)))
    (freeLie_of_mem_homogeneous_one _)

/-- Lifting any tame metabelian approximation `φ̄ ∈ TAut(Mₙ)` with `φ̄⁻¹ * ψ ∈ IAut₄(Mₙ)` to a tame
automorphism `φ ∈ TAut(Lₙ)` of the free Lie algebra (`main.tex:465-470`): `φ` automatically lies in
`IAut₃(Lₙ)` and decomposes on the generators as
`φ(z₀) = z₀ + [[z₀, [z₁, z₂]], z₃] + v₀ + w₀` and `φ(zᵢ) = zᵢ + vᵢ + wᵢ` (`i ≠ 0`), where each
`vᵢ` is homogeneous of degree `4` in `L''_n` and each `wᵢ` lies in `tailSubmodule K (Fin n) 4`. -/
theorem exists_freeLie_lift_ozkurtEkiciApprox (K : Type*) [CommRing K] (n : ℕ) (hn : 4 ≤ n)
    {φ_bar : FreeMetabelianLie K (Fin n) ≃ₗ⁅K⁆ FreeMetabelianLie K (Fin n)}
    (hTame : φ_bar ∈ FreeMetabelianLie.TAut K (Fin n))
    (hApprox : φ_bar⁻¹ * ozkurtEkiciPsi K n hn ∈
      LieEquiv.IAut K (FreeMetabelianLie K (Fin n)) 4) :
    ∃ φ ∈ FreeLieAlgebra.TAut K (Fin n) ⊓ LieEquiv.IAut K (FreeLieAlgebra K (Fin n)) 3,
      FreeLieAlgebra.toMetabelianAut K (Fin n) φ = φ_bar ∧
      ∃ v w : Fin n → FreeLieAlgebra K (Fin n),
        (∀ i, v i ∈ (LieAlgebra.derivedSeries K (FreeLieAlgebra K (Fin n)) 2).toSubmodule ⊓
          TauCeti.FreeLieAlgebra.homogeneousSubmodule K (Fin n) 4) ∧
        (∀ i, w i ∈ FreeLieAlgebra.tailSubmodule K (Fin n) 4) ∧
        φ (FreeLieAlgebra.of K ⟨0, by omega⟩) =
          FreeLieAlgebra.of K ⟨0, by omega⟩ +
            ⁅⁅FreeLieAlgebra.of K (⟨0, by omega⟩ : Fin n),
              ⁅FreeLieAlgebra.of K (⟨1, by omega⟩ : Fin n),
                FreeLieAlgebra.of K (⟨2, by omega⟩ : Fin n)⁆⁆,
              FreeLieAlgebra.of K (⟨3, by omega⟩ : Fin n)⁆ +
            v ⟨0, by omega⟩ + w ⟨0, by omega⟩ ∧
        ∀ i : Fin n, i ≠ ⟨0, by omega⟩ →
          φ (FreeLieAlgebra.of K i) = FreeLieAlgebra.of K i + v i + w i := by
  classical
  obtain ⟨φ, hφT, hπ⟩ := FreeMetabelianLie.exists_tame_lift hTame
  let i0 : Fin n := ⟨0, by omega⟩
  let ℋ := TauCeti.FreeLieAlgebra.homogeneousSubmodule K (Fin n)
  let target : Fin n → FreeLieAlgebra K (Fin n) :=
    fun i ↦ if i = i0 then ozkurtEkiciFreeLieTerm K n hn else 0
  let δ : Fin n → FreeLieAlgebra K (Fin n) :=
    fun i ↦ φ (FreeLieAlgebra.of K i) - (FreeLieAlgebra.of K i + target i)
  have hdiff_meta : ∀ i : Fin n,
      FreeMetabelianLie.mk K (Fin n) (δ i) ∈ FreeMetabelianLie.tailSubmodule K (Fin n) 4 := by
    intro i
    have hz : (φ_bar⁻¹ * ozkurtEkiciPsi K n hn) (FreeMetabelianLie.of K i) -
        FreeMetabelianLie.of K i ∈ FreeMetabelianLie.tailSubmodule K (Fin n) 4 :=
      FreeMetabelianLie.mem_IAut_iff_of.1 hApprox i
    have hmap : φ_bar ((φ_bar⁻¹ * ozkurtEkiciPsi K n hn) (FreeMetabelianLie.of K i) -
        FreeMetabelianLie.of K i) ∈ FreeMetabelianLie.tailSubmodule K (Fin n) 4 := by
      rw [FreeMetabelianLie.tailSubmodule_eq_lowerCentralSeries] at hz ⊢
      exact LieIdeal.map_lowerCentralSeries_le (f := φ_bar.toLieHom) 4 (LieIdeal.mem_map hz)
    have hneg := (FreeMetabelianLie.tailSubmodule K (Fin n) 4).neg_mem hmap
    rw [LieEquiv.aut_mul_apply, map_sub,
      show φ_bar (φ_bar⁻¹ (ozkurtEkiciPsi K n hn (FreeMetabelianLie.of K i))) =
        ozkurtEkiciPsi K n hn (FreeMetabelianLie.of K i) from φ_bar.apply_symm_apply _,
      neg_sub] at hneg
    have hmk_eq : FreeMetabelianLie.mk K (Fin n) (δ i) =
        φ_bar (FreeMetabelianLie.of K i) - ozkurtEkiciPsi K n hn (FreeMetabelianLie.of K i) := by
      dsimp only [δ, target]
      rw [map_sub, map_add, ← FreeLieAlgebra.toMetabelianAut_of, hπ, FreeMetabelianLie.mk_of]
      by_cases hi : i = i0
      · subst hi
        dsimp only [i0]
        simp only [↓reduceIte, ozkurtEkiciFreeLieTerm, LieHom.map_lie, FreeMetabelianLie.mk_of,
          ozkurtEkiciPsi_apply_zero K n hn]
      · rw [ite_eq_right hi, map_zero, add_zero, ozkurtEkiciPsi_apply_ne_zero K n hn hi]
    rwa [hmk_eq]
  have hδ_le3 : ∀ (i : Fin n) {d : ℕ}, d ≤ 3 →
      (DirectSum.decompose ℋ (δ i) d : FreeLieAlgebra K (Fin n)) = 0 := by
    intro i d hd
    have hmk0 : FreeMetabelianLie.mk K (Fin n) (DirectSum.decompose ℋ (δ i) d : _) = 0 := by
      rw [← FreeMetabelianLie.mk_decompose]
      exact (FreeMetabelianLie.mem_tailSubmodule_iff K (Fin n)).1 (hdiff_meta i) d (by omega)
    exact FreeMetabelianLie.eq_zero_of_mk_eq_zero_of_mem_le_three K (Fin n)
      (Submodule.mem_iSup_of_mem d (Submodule.mem_iSup_of_mem hd (DirectSum.decompose ℋ (δ i) d).2))
      hmk0
  have hδ_tail3 : ∀ i : Fin n, δ i ∈ FreeLieAlgebra.tailSubmodule K (Fin n) 3 := fun i ↦
    (FreeLieAlgebra.mem_tailSubmodule_iff K (Fin n)).2 fun d hd ↦ hδ_le3 i hd
  have htarget_tail3 : ∀ i : Fin n, target i ∈ FreeLieAlgebra.tailSubmodule K (Fin n) 3 := by
    intro i; dsimp only [target]; split_ifs
    · exact Submodule.mem_iSup_of_mem 4
        (Submodule.mem_iSup_of_mem (by decide : 3 < 4)
          (ozkurtEkiciFreeLieTerm_mem_homogeneous_four K n hn))
    · exact (FreeLieAlgebra.tailSubmodule K (Fin n) 3).zero_mem
  have hφI : φ ∈ LieEquiv.IAut K (FreeLieAlgebra K (Fin n)) 3 := by
    rw [FreeLieAlgebra.mem_IAut_iff_of]; intro i
    have hid : φ (FreeLieAlgebra.of K i) - FreeLieAlgebra.of K i = target i + δ i := by
      dsimp only [δ]; abel
    rw [hid]
    exact (FreeLieAlgebra.tailSubmodule K (Fin n) 3).add_mem (htarget_tail3 i) (hδ_tail3 i)
  let v : Fin n → FreeLieAlgebra K (Fin n) := fun i ↦ (DirectSum.decompose ℋ (δ i) 4 : _)
  let w : Fin n → FreeLieAlgebra K (Fin n) := fun i ↦ δ i - v i
  refine ⟨φ, ⟨hφT, hφI⟩, hπ, v, w, ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨?_, (DirectSum.decompose ℋ (δ i) 4).2⟩
    change v i ∈ LieAlgebra.derivedSeries K (FreeLieAlgebra K (Fin n)) 2
    rw [← FreeMetabelianLie.mk_eq_zero_iff, ← FreeMetabelianLie.mk_decompose]
    exact (FreeMetabelianLie.mem_tailSubmodule_iff K (Fin n)).1 (hdiff_meta i) 4 le_rfl
  · intro i
    rw [FreeLieAlgebra.mem_tailSubmodule_iff]; intro d hd
    change (DirectSum.decompose ℋ (δ i - v i) d : FreeLieAlgebra K (Fin n)) = 0
    rw [DirectSum.decompose_sub, DirectSum.sub_apply, Submodule.coe_sub]
    rcases (by omega : d ≤ 3 ∨ d = 4) with hd3 | rfl
    · rw [hδ_le3 i hd3, DirectSum.decompose_of_mem_ne ℋ (DirectSum.decompose ℋ (δ i) 4).2
        (by omega), sub_zero]
    · rw [DirectSum.decompose_of_mem_same ℋ (DirectSum.decompose ℋ (δ i) 4).2, sub_self]
  · dsimp only [w, δ, target, i0, ozkurtEkiciFreeLieTerm]
    rw [ite_eq_left rfl]; abel
  · intro i hi
    dsimp only [w, δ, target, i0]
    rw [ite_eq_right hi, add_zero]; abel

/-- **Bryant–Drensky trace identity on the lifted Özkurt–Ekici automorphism** (`main.tex:476-480`,
applying `[BD93-1, Theorem 3.7]`): for any `φ ∈ TAut(Lₙ)` over a field `K` (`4 ≤ n`) decomposing on
the generators as `φ(z₀) = z₀ + [[z₀, [z₁, z₂]], z₃] + v₀ + w₀` and `φ(zᵢ) = zᵢ + vᵢ + wᵢ` (`i ≠ 0`)
with `vᵢ` homogeneous of degree `4` and `wᵢ ∈ tailSubmodule K (Fin n) 4`, we have
`z₃ [z₁, z₂] + ∑ᵢ ∂vᵢ/∂zᵢ ∈ [U(Lₙ), U(Lₙ)]`. -/
theorem ozkurtEkici_trace_in_commutatorSubspace (K : Type*) [Field K] (n : ℕ) (hn : 4 ≤ n)
    {φ : FreeLieAlgebra K (Fin n) ≃ₗ⁅K⁆ FreeLieAlgebra K (Fin n)}
    (hTame : φ ∈ FreeLieAlgebra.TAut K (Fin n))
    {v w : Fin n → FreeLieAlgebra K (Fin n)}
    (hv : ∀ i, v i ∈ TauCeti.FreeLieAlgebra.homogeneousSubmodule K (Fin n) 4)
    (hw : ∀ i, w i ∈ FreeLieAlgebra.tailSubmodule K (Fin n) 4)
    (h0 : φ (FreeLieAlgebra.of K ⟨0, by omega⟩) =
      FreeLieAlgebra.of K ⟨0, by omega⟩ +
        ⁅⁅FreeLieAlgebra.of K (⟨0, by omega⟩ : Fin n),
          ⁅FreeLieAlgebra.of K (⟨1, by omega⟩ : Fin n),
            FreeLieAlgebra.of K (⟨2, by omega⟩ : Fin n)⁆⁆,
          FreeLieAlgebra.of K (⟨3, by omega⟩ : Fin n)⁆ +
        v ⟨0, by omega⟩ + w ⟨0, by omega⟩)
    (hne : ∀ i : Fin n, i ≠ ⟨0, by omega⟩ →
      φ (FreeLieAlgebra.of K i) = FreeLieAlgebra.of K i + v i + w i) :
    FreeAlgebra.ι K (⟨3, by omega⟩ : Fin n) *
        (FreeAlgebra.ι K ⟨1, by omega⟩ * FreeAlgebra.ι K ⟨2, by omega⟩ -
          FreeAlgebra.ι K ⟨2, by omega⟩ * FreeAlgebra.ι K ⟨1, by omega⟩) +
      ∑ i : Fin n, FreeAlgebra.leftFoxDeriv K i
        (FreeLieAlgebra.toFreeAlgebra K (Fin n) (v i)) ∈
      FreeAlgebra.commutatorSubspace K (Fin n) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let ℋ := TauCeti.FreeLieAlgebra.homogeneousSubmodule K (Fin n)
  have ht0 : ozkurtEkiciFreeLieTerm K n hn ∈ ℋ 4 :=
    ozkurtEkiciFreeLieTerm_mem_homogeneous_four K n hn
  have hmem3 : ∀ x ∈ ℋ 4, x ∈ FreeLieAlgebra.tailSubmodule K (Fin n) 3 := fun x hx ↦
    Submodule.mem_iSup_of_mem 4 (Submodule.mem_iSup_of_mem (by decide : 3 < 4) hx)
  have hIAut : φ ∈ LieEquiv.IAut K (FreeLieAlgebra K (Fin n)) 3 := by
    rw [FreeLieAlgebra.mem_IAut_iff_of]; intro i
    have hw3 : w i ∈ FreeLieAlgebra.tailSubmodule K (Fin n) 3 :=
      FreeLieAlgebra.tailSubmodule_antitone K (Fin n) (by decide : 3 ≤ 4) (hw i)
    by_cases hi : i = i0
    · subst hi
      have hsub : φ (FreeLieAlgebra.of K i0) - FreeLieAlgebra.of K i0 =
          ozkurtEkiciFreeLieTerm K n hn + v i0 + w i0 := by
        rw [h0]; dsimp only [i0, ozkurtEkiciFreeLieTerm]; abel
      rw [hsub]
      exact (FreeLieAlgebra.tailSubmodule K (Fin n) 3).add_mem
        ((FreeLieAlgebra.tailSubmodule K (Fin n) 3).add_mem (hmem3 _ ht0) (hmem3 _ (hv i0))) hw3
    · have hsub : φ (FreeLieAlgebra.of K i) - FreeLieAlgebra.of K i = v i + w i := by
        rw [hne i hi]; abel
      rw [hsub]
      exact (FreeLieAlgebra.tailSubmodule K (Fin n) 3).add_mem (hmem3 _ (hv i)) hw3
  have hBD := FreeLieAlgebra.sum_leftFoxDeriv_mem_commutatorSubspace_of_mem_TAut_inter_IAut
    (by decide : 1 ≤ 3) hTame hIAut
  have hdeg4 : ∀ i : Fin n,
      (DirectSum.decompose ℋ (φ (FreeLieAlgebra.of K i) - FreeLieAlgebra.of K i) (3 + 1) :
        FreeLieAlgebra K (Fin n)) =
        (if i = i0 then ozkurtEkiciFreeLieTerm K n hn else 0) + v i := by
    intro i
    have hw4 : (DirectSum.decompose ℋ (w i) 4 : FreeLieAlgebra K (Fin n)) = 0 :=
      (FreeLieAlgebra.mem_tailSubmodule_iff K (Fin n)).1 (hw i) 4 le_rfl
    have hv4 : (DirectSum.decompose ℋ (v i) 4 : FreeLieAlgebra K (Fin n)) = v i :=
      DirectSum.decompose_of_mem_same ℋ (hv i)
    by_cases hi : i = i0
    · subst hi
      have hsub : φ (FreeLieAlgebra.of K i0) - FreeLieAlgebra.of K i0 =
          ozkurtEkiciFreeLieTerm K n hn + v i0 + w i0 := by
        rw [h0]; dsimp only [i0, ozkurtEkiciFreeLieTerm]; abel
      change (DirectSum.decompose ℋ (φ (FreeLieAlgebra.of K i0) - FreeLieAlgebra.of K i0) 4 :
        FreeLieAlgebra K (Fin n)) = _
      rw [hsub, DirectSum.decompose_add, DirectSum.decompose_add, DirectSum.add_apply,
        DirectSum.add_apply, Submodule.coe_add, Submodule.coe_add,
        DirectSum.decompose_of_mem_same ℋ ht0, hv4, hw4, add_zero, ite_eq_left rfl]
    · have hsub : φ (FreeLieAlgebra.of K i) - FreeLieAlgebra.of K i = v i + w i := by
        rw [hne i hi]; abel
      change (DirectSum.decompose ℋ (φ (FreeLieAlgebra.of K i) - FreeLieAlgebra.of K i) 4 :
        FreeLieAlgebra K (Fin n)) = _
      rw [hsub, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, hv4, hw4,
        add_zero, ite_eq_right hi, zero_add]
  have hsum_eq : (∑ i : Fin n, FreeAlgebra.leftFoxDeriv K i
      (FreeLieAlgebra.toFreeAlgebra K (Fin n)
        (DirectSum.decompose ℋ (φ (FreeLieAlgebra.of K i) - FreeLieAlgebra.of K i) (3 + 1) :
          FreeLieAlgebra K (Fin n)))) =
      (∑ i : Fin n, FreeAlgebra.leftFoxDeriv K i
        (FreeLieAlgebra.toFreeAlgebra K (Fin n)
          (if i = i0 then ozkurtEkiciFreeLieTerm K n hn else 0))) +
      ∑ i : Fin n, FreeAlgebra.leftFoxDeriv K i
        (FreeLieAlgebra.toFreeAlgebra K (Fin n) (v i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hdeg4 i, map_add, map_add]
  rw [hsum_eq] at hBD
  have hfirst : (∑ i : Fin n, FreeAlgebra.leftFoxDeriv K i
      (FreeLieAlgebra.toFreeAlgebra K (Fin n)
        (if i = i0 then ozkurtEkiciFreeLieTerm K n hn else 0))) =
      FreeAlgebra.ι K (⟨3, by omega⟩ : Fin n) *
        (FreeAlgebra.ι K ⟨1, by omega⟩ * FreeAlgebra.ι K ⟨2, by omega⟩ -
          FreeAlgebra.ι K ⟨2, by omega⟩ * FreeAlgebra.ι K ⟨1, by omega⟩) := by
    rw [Finset.sum_eq_single i0]
    · rw [ite_eq_left rfl]; dsimp only [ozkurtEkiciFreeLieTerm, i0]
      rw [FreeLieAlgebra.leftFoxDeriv_toFreeAlgebra_lie_lie_of_lie_of]
      simp [show (⟨0, by omega⟩ : Fin n) ≠ ⟨3, by omega⟩ by simp,
        show (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ by simp,
        show (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ by simp]
    · intro i _ hi; simp [hi]
    · intro hmem; exact absurd (Finset.mem_univ i0) hmem
  rwa [hfirst] at hBD

/-- **Refutation of the final step in `[OE, Theorem 4.1]`** (`main.tex:482`): under the hypotheses
of `ozkurtEkici_trace_in_commutatorSubspace`, the sum `∑ᵢ ∂vᵢ/∂zᵢ` does **not** belong to the
commutator subspace `[U(Lₙ), U(Lₙ)]`. -/
theorem ozkurtEkici_sum_leftFoxDeriv_v_not_mem_commutatorSubspace (K : Type*) [Field K]
    (n : ℕ) (hn : 4 ≤ n)
    {φ : FreeLieAlgebra K (Fin n) ≃ₗ⁅K⁆ FreeLieAlgebra K (Fin n)}
    (hTame : φ ∈ FreeLieAlgebra.TAut K (Fin n))
    {v w : Fin n → FreeLieAlgebra K (Fin n)}
    (hv : ∀ i, v i ∈ TauCeti.FreeLieAlgebra.homogeneousSubmodule K (Fin n) 4)
    (hw : ∀ i, w i ∈ FreeLieAlgebra.tailSubmodule K (Fin n) 4)
    (h0 : φ (FreeLieAlgebra.of K ⟨0, by omega⟩) =
      FreeLieAlgebra.of K ⟨0, by omega⟩ +
        ⁅⁅FreeLieAlgebra.of K (⟨0, by omega⟩ : Fin n),
          ⁅FreeLieAlgebra.of K (⟨1, by omega⟩ : Fin n),
            FreeLieAlgebra.of K (⟨2, by omega⟩ : Fin n)⁆⁆,
          FreeLieAlgebra.of K (⟨3, by omega⟩ : Fin n)⁆ +
        v ⟨0, by omega⟩ + w ⟨0, by omega⟩)
    (hne : ∀ i : Fin n, i ≠ ⟨0, by omega⟩ →
      φ (FreeLieAlgebra.of K i) = FreeLieAlgebra.of K i + v i + w i) :
    ∑ i : Fin n, FreeAlgebra.leftFoxDeriv K i
        (FreeLieAlgebra.toFreeAlgebra K (Fin n) (v i)) ∉
      FreeAlgebra.commutatorSubspace K (Fin n) := fun hmem ↦ by
  have hdiff := Submodule.sub_mem _
    (ozkurtEkici_trace_in_commutatorSubspace K n hn hTame hv hw h0 hne) hmem
  rw [add_sub_cancel_right, ← one_smul K (FreeAlgebra.ι K _ * _)] at hdiff
  exact FreeAlgebra.mul_commutator_not_mem_commutatorSubspace
    (by simp : (⟨3, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩)
    (by simp : (⟨3, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩)
    (by simp : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩) (one_ne_zero : (1 : K) ≠ 0) hdiff

/-- **Unconditional Section 3 counterexample to `[OE, Theorem 4.1]`** (`main.tex:455-482`): for any
field `K` and `4 ≤ n` with `5 ≤ n ∨ ¬ CharP K 3`, there exist degree-`4` elements
`v₀, …, v_{n-1} ∈ L''_n` arising from a genuine tame lift `φ ∈ TAut(Lₙ) ∩ IAut₃(Lₙ)` of a tame
metabelian approximation to `ψ` whose left Fox derivative sum `∑ᵢ ∂vᵢ/∂zᵢ` lies outside
`[U(Lₙ), U(Lₙ)]`. -/
theorem exists_ozkurtEkici_trace_counterexample (K : Type*) [Field K] (n : ℕ) (hn : 4 ≤ n)
    (hchar : 5 ≤ n ∨ ¬ CharP K 3) :
    ∃ φ ∈ FreeLieAlgebra.TAut K (Fin n) ⊓ LieEquiv.IAut K (FreeLieAlgebra K (Fin n)) 3,
      ∃ v w : Fin n → FreeLieAlgebra K (Fin n),
        (∀ i, v i ∈ (LieAlgebra.derivedSeries K (FreeLieAlgebra K (Fin n)) 2).toSubmodule ⊓
          TauCeti.FreeLieAlgebra.homogeneousSubmodule K (Fin n) 4) ∧
        (∀ i, w i ∈ FreeLieAlgebra.tailSubmodule K (Fin n) 4) ∧
        φ (FreeLieAlgebra.of K ⟨0, by omega⟩) =
          FreeLieAlgebra.of K ⟨0, by omega⟩ +
            ⁅⁅FreeLieAlgebra.of K (⟨0, by omega⟩ : Fin n),
              ⁅FreeLieAlgebra.of K (⟨1, by omega⟩ : Fin n),
                FreeLieAlgebra.of K (⟨2, by omega⟩ : Fin n)⁆⁆,
              FreeLieAlgebra.of K (⟨3, by omega⟩ : Fin n)⁆ +
            v ⟨0, by omega⟩ + w ⟨0, by omega⟩ ∧
        (∀ i : Fin n, i ≠ ⟨0, by omega⟩ →
          φ (FreeLieAlgebra.of K i) = FreeLieAlgebra.of K i + v i + w i) ∧
        ∑ i : Fin n, FreeAlgebra.leftFoxDeriv K i
            (FreeLieAlgebra.toFreeAlgebra K (Fin n) (v i)) ∉
          FreeAlgebra.commutatorSubspace K (Fin n) := by
  obtain ⟨φ_bar, ⟨hT_bar, -⟩, hApprox⟩ := exists_tame_approx_ozkurtEkiciPsi K n hn hchar
  obtain ⟨φ, hφ, -, v, w, hv, hw, h0, hne⟩ :=
    exists_freeLie_lift_ozkurtEkiciApprox K n hn hT_bar hApprox
  exact ⟨φ, hφ, v, w, hv, hw, h0, hne,
    ozkurtEkici_sum_leftFoxDeriv_v_not_mem_commutatorSubspace K n hn hφ.1
      (fun i ↦ (hv i).2) hw h0 hne⟩

end FreeLieLiftAndTrace

end Papers.arxiv_2401_07182

end
