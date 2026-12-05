module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Besselman, Mika Göös, Siyao Guo,
   Gilbert Maystre, Weiqiang Yuan, "Direct Sums for Parity Decision Trees", arXiv:2412.06552,
   https://arxiv.org/abs/2412.06552. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06552.Discrepancy
public import Papers.arxiv_2412_06552.LinearZMod2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Parity Decision Tree Direct Sums

Formalization of Appendix A.1 and `theorem:deterministic_direct_sums` of `arXiv:2412.06552`:
parity certificate complexity `C(f)`, Fourier sparsity `spar(f)`, the direct-sum theorem for
parity certificate complexity (`lemma:direct_sum_for_C`), self-contained proofs of the
Zhang–Shi bound `D(f) ≤ C(f)^2` and the Tsang–Wong–Xie–Zhang bound `D(f) ≤ C(f) · log₂(spar(f))`,
and the resulting deterministic direct-sum lower bounds (`theorem:deterministic_direct_sums`).

## Main definitions

* `IsParityCert`, `affineCodim`, `parityCertAt`, `parityCertComplexity`: parity certificates and
  parity certificate complexity `C(f)`.
* `boolToReal`, `fourierSparsity`: `{0, 1}`-valued Boolean embedding and Fourier sparsity
  `spar(f) = |{z | f̂(z) ≠ 0}|`.

## Main results

* `parityCertComplexity_le_detComplexity`: `C(f) ≤ D(f)`.
* `direct_sum_for_C`: `C(f^k) ≥ k · C(f)` (`lemma:direct_sum_for_C`).
* `detComplexity_le_parityCertComplexity_sq`: `D(f) ≤ C(f)^2` (Zhang–Shi).
* `detComplexity_le_parityCertComplexity_mul_log_spar`: `D(f) ≤ C(f) · ⌊log₂(spar(f))⌋`
  (Tsang–Wong–Xie–Zhang).
* `deterministic_direct_sums`: `D(f^k) ≥ k · √D(f)` and
  `D(f^k) ≥ k · D(f) / log₂(spar(f))` (`theorem:deterministic_direct_sums`).
-/

public section

namespace Papers.arxiv_2412_06552

open scoped BigOperators

section DeterministicDirectSum

variable {ι β : Type*} [Fintype ι]

/-! ### Parity Certificate Complexity and Fourier Sparsity -/

/-- `S` is a parity certificate for `(f, x)` if `x ∈ S` and `f` is constant on `S`. -/
@[expose] def IsParityCert (f : (ι → ZMod 2) → β) (x : ι → ZMod 2)
    (S : AffineSubspace (ZMod 2) (ι → ZMod 2)) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, f y = f x

/-- Codimension `|ι| - dim(S.direction)` of an affine subspace `S` in `ι → ZMod 2`. -/
noncomputable def affineCodim (S : AffineSubspace (ZMod 2) (ι → ZMod 2)) : ℕ :=
  Fintype.card ι - Module.finrank (ZMod 2) S.direction

theorem affineCodim_eq_finrank_orth (S : AffineSubspace (ZMod 2) (ι → ZMod 2)) :
    affineCodim S = Module.finrank (ZMod 2) (orthSub S.direction) := by
  have h := finrank_add_finrank_orthSub S.direction
  simp only [affineCodim]
  omega

/-- Local parity certificate complexity `C(f, x)`: minimum codimension of a parity certificate for
`(f, x)`. -/
noncomputable def parityCertAt (f : (ι → ZMod 2) → β) (x : ι → ZMod 2) : ℕ :=
  sInf {d : ℕ | ∃ S : AffineSubspace (ZMod 2) (ι → ZMod 2),
    IsParityCert f x S ∧ affineCodim S ≤ d}

/-- Parity certificate complexity `C(f) = max_x C(f, x)`. -/
noncomputable def parityCertComplexity (f : (ι → ZMod 2) → β) : ℕ :=
  let _ : DecidableEq ι := Classical.decEq ι
  Finset.univ.sup (parityCertAt f)

/-- `{0, 1}`-valued real embedding of a Boolean bit (`false ↦ 0`, `true ↦ 1`). -/
@[expose] def boolToReal (b : Bool) : ℝ :=
  if b then 1 else 0

/-- Fourier sparsity `spar(f) = |{z | f̂(z) ≠ 0}|` of the `{0, 1}`-valued Boolean function `f`. -/
noncomputable def fourierSparsity (f : (ι → ZMod 2) → Bool) : ℕ :=
  let _ : DecidableEq ι := Classical.decEq ι
  let _ := Classical.propDecidable
  (Finset.univ.filter fun z : ι → ZMod 2 => fourierTransform (boolToReal ∘ f) z ≠ 0).card

private theorem fourierSparsity_eq (f : (ι → ZMod 2) → Bool) [Fintype (ι → ZMod 2)]
    [DecidablePred (fun z : ι → ZMod 2 => fourierTransform (boolToReal ∘ f) z ≠ 0)] :
    fourierSparsity f =
      (Finset.univ.filter fun z : ι → ZMod 2 => fourierTransform (boolToReal ∘ f) z ≠ 0).card := by
  unfold fourierSparsity
  exact congrArg Finset.card (by ext z; simp)

theorem parityCertAt_le_card (f : (ι → ZMod 2) → β) (x : ι → ZMod 2) :
    parityCertAt f x ≤ Fintype.card ι := by
  refine Nat.sInf_le ⟨AffineSubspace.mk' x ⊥, ⟨?_, ?_⟩, ?_⟩
  · exact AffineSubspace.self_mem_mk' x ⊥
  · intro y hy
    rw [AffineSubspace.mem_mk', Submodule.mem_bot, vsub_eq_zero_iff_eq] at hy
    rw [hy]
  · simp [affineCodim]

theorem exists_parityCert_eq_parityCertAt (f : (ι → ZMod 2) → β) (x : ι → ZMod 2) :
    ∃ S : AffineSubspace (ZMod 2) (ι → ZMod 2),
      IsParityCert f x S ∧ affineCodim S = parityCertAt f x := by
  have hne : {d : ℕ | ∃ S : AffineSubspace (ZMod 2) (ι → ZMod 2),
      IsParityCert f x S ∧ affineCodim S ≤ d}.Nonempty := by
    refine ⟨Fintype.card ι, AffineSubspace.mk' x ⊥, ⟨AffineSubspace.self_mem_mk' x ⊥, ?_⟩, ?_⟩
    · intro y hy
      rw [AffineSubspace.mem_mk', Submodule.mem_bot, vsub_eq_zero_iff_eq] at hy
      rw [hy]
    · simp [affineCodim]
  obtain ⟨S, hcert, hle⟩ := Nat.sInf_mem hne
  exact ⟨S, hcert, le_antisymm hle (Nat.sInf_le ⟨S, hcert, le_rfl⟩)⟩

theorem parityCertAt_le_parityCertComplexity (f : (ι → ZMod 2) → β) (x : ι → ZMod 2) :
    parityCertAt f x ≤ parityCertComplexity f := by
  classical
  exact Finset.le_sup (f := parityCertAt f) (Finset.mem_univ x)

theorem exists_parityCertAt_eq_parityCertComplexity (f : (ι → ZMod 2) → β) :
    ∃ x : ι → ZMod 2, parityCertAt f x = parityCertComplexity f := by
  classical
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ (parityCertAt f) Finset.univ_nonempty
  refine ⟨x, le_antisymm (parityCertAt_le_parityCertComplexity f x) ?_⟩
  exact Finset.sup_le fun y _ => hx y (Finset.mem_univ y)

/-- Helper: every deterministic parity tree `T` produces, for every input `x`, an affine subspace
`S` of codimension `≤ T.depth` containing `x` on which `T.eval` is constant. -/
private theorem exists_leaf_subspace_of_parityTree (T : ParityTree ι β) (x : ι → ZMod 2) :
    ∃ S : AffineSubspace (ZMod 2) (ι → ZMod 2),
      x ∈ S ∧ affineCodim S ≤ T.depth ∧ ∀ y ∈ S, T.eval y = T.eval x := by
  induction T with
  | leaf b =>
    refine ⟨⊤, trivial, ?_, fun _ _ => rfl⟩
    rw [affineCodim, AffineSubspace.direction_top, finrank_top, Module.finrank_pi_fintype,
      Module.finrank_self]
    simp
  | node a t₀ t₁ ih₀ ih₁ =>
    have hcod_step : ∀ (b : ZMod 2) (hb : dotProduct a x = b)
        (S : AffineSubspace (ZMod 2) (ι → ZMod 2)) (hxS : x ∈ S),
        affineCodim (ParityTree.parityHyperplane a b ⊓ S) ≤ affineCodim S + 1 := by
      intro b hb S hxS
      have hxH : x ∈ ParityTree.parityHyperplane a b :=
        (ParityTree.mem_parityHyperplane a b x).mpr hb
      have hdir : (ParityTree.parityHyperplane a b ⊓ S).direction =
          (ParityTree.parityHyperplane a b).direction ⊓ S.direction :=
        AffineSubspace.direction_inf_of_mem hxH hxS
      rw [affineCodim_eq_finrank_orth, affineCodim_eq_finrank_orth, hdir, orthSub_inf,
        direction_parityHyperplane hxH, orthSub_orthSub]
      have h2 := Submodule.finrank_sup_add_finrank_inf_eq
        (Submodule.span (ZMod 2) {a}) (orthSub S.direction)
      have hspan :
          Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({a} : Set (ι → ZMod 2))) ≤ 1 := by
        simpa using finrank_span_le_card (R := ZMod 2) ({a} : Set (ι → ZMod 2))
      omega
    by_cases hax : dotProduct a x = 0
    · obtain ⟨S, hxS, hcod, heval⟩ := ih₀
      have hxS' : x ∈ ParityTree.parityHyperplane a 0 ⊓ S :=
        ⟨(ParityTree.mem_parityHyperplane a 0 x).mpr hax, hxS⟩
      have hcod' := hcod_step 0 hax S hxS
      refine ⟨ParityTree.parityHyperplane a 0 ⊓ S, hxS', ?_, fun y hy => ?_⟩
      · simp only [ParityTree.depth_node]
        have := le_max_left t₀.depth t₁.depth
        omega
      · have hay : dotProduct a y = 0 := (ParityTree.mem_parityHyperplane a 0 y).mp hy.1
        simp only [ParityTree.eval_node, hax, hay, ↓reduceIte]
        exact heval y hy.2
    · have hax1 : dotProduct a x = 1 := (zmod2_eq_zero_or_one _).resolve_left hax
      obtain ⟨S, hxS, hcod, heval⟩ := ih₁
      have hxS' : x ∈ ParityTree.parityHyperplane a 1 ⊓ S :=
        ⟨(ParityTree.mem_parityHyperplane a 1 x).mpr hax1, hxS⟩
      have hcod' := hcod_step 1 hax1 S hxS
      refine ⟨ParityTree.parityHyperplane a 1 ⊓ S, hxS', ?_, fun y hy => ?_⟩
      · simp only [ParityTree.depth_node]
        have := le_max_right t₀.depth t₁.depth
        omega
      · have hay1 : dotProduct a y = 1 := (ParityTree.mem_parityHyperplane a 1 y).mp hy.1
        have hay0 : dotProduct a y ≠ 0 := by rw [hay1]; decide
        simp only [ParityTree.eval_node, hax, hay0, ↓reduceIte]
        exact heval y hy.2

/-- Parity certificate complexity is at most deterministic parity tree complexity: `C(f) ≤ D(f)`. -/
theorem parityCertComplexity_le_detComplexity (f : (ι → ZMod 2) → β) :
    parityCertComplexity f ≤ detComplexity f := by
  classical
  obtain ⟨T, hT, hTd⟩ := exists_computes_depth_eq_detComplexity f
  rw [← hTd]
  refine Finset.sup_le fun x _ => ?_
  obtain ⟨S, hxS, hcod, heval⟩ := exists_leaf_subspace_of_parityTree T x
  refine Nat.sInf_le ⟨S, ⟨hxS, fun y hy => ?_⟩, hcod⟩
  rw [← hT y, ← hT x, heval y hy]

/-- **Lemma (`lemma:direct_sum_for_C`)**: Parity certificate complexity satisfies a perfect direct
sum: `C(f^k) ≥ k · C(f)` for every `f` and `k`. -/
theorem direct_sum_for_C (f : (ι → ZMod 2) → β) (k : ℕ) :
    k * parityCertComplexity f ≤ parityCertComplexity (directSumFun k f) := by
  classical
  obtain ⟨x₀, hx₀⟩ := exists_parityCertAt_eq_parityCertComplexity f
  let y₀ : Fin k × ι → ZMod 2 := fun p => x₀ p.2
  obtain ⟨S, hcert, hcod⟩ := exists_parityCert_eq_parityCertAt (directSumFun k f) y₀
  set C : Submodule (ZMod 2) (Fin k × ι → ZMod 2) := orthSub S.direction
  have hpure_le : ∀ i : Fin k, parityCertComplexity f ≤ pureRank C i := by
    intro i
    -- Embedding copy `i` into `(Fin k × ι) → ZMod 2`
    let emb : (ι → ZMod 2) →ₗ[ZMod 2] (Fin k × ι → ZMod 2) :=
      { toFun := fun v p => if p.1 = i then v p.2 else 0
        map_add' := fun u v => by ext ⟨j, a⟩; by_cases h : j = i <;> simp [h]
        map_smul' := fun c v => by ext ⟨j, a⟩; by_cases h : j = i <;> simp [h] }
    -- Projection of `S.direction` onto copy `i`
    let proj : S.direction →ₗ[ZMod 2] (ι → ZMod 2) :=
      { toFun := fun v j => v.1 (i, j)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    set Dᵢ : Submodule (ZMod 2) (ι → ZMod 2) := LinearMap.range proj
    -- `orthSub Dᵢ` embeds linearly isomorphically into `C ⊓ pureCoordSubspace k ι i`
    have hemb_mem : ∀ w : ι → ZMod 2, w ∈ orthSub Dᵢ ↔ emb w ∈ C ⊓ pureCoordSubspace k ι i := by
      intro w
      simp only [mem_orthSub, Submodule.mem_inf, mem_pureCoordSubspace, C]
      have hdot : ∀ v : Fin k × ι → ZMod 2,
          dotProduct (emb w) v = dotProduct w (fun j => v (i, j)) := fun v => by
        simp only [dotProduct, Fintype.sum_prod_type, emb, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hne; simp [hne]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      constructor
      · intro hw
        refine ⟨fun v hv => ?_, fun p hp => by simp [emb, hp]⟩
        rw [hdot]
        exact hw (fun j => v (i, j)) ⟨⟨v, hv⟩, rfl⟩
      · rintro ⟨hw, _⟩ u ⟨⟨v, hv⟩, rfl⟩
        have := hw v hv
        rwa [hdot] at this
    have hfinrank : Module.finrank (ZMod 2) (orthSub Dᵢ) = pureRank C i := by
      let e : orthSub Dᵢ ≃ₗ[ZMod 2] ↥(C ⊓ pureCoordSubspace k ι i) :=
        { toFun := fun w => ⟨emb w.1, (hemb_mem w.1).mp w.2⟩
          map_add' := fun u v => Subtype.ext (emb.map_add u.1 v.1)
          map_smul' := fun c u => Subtype.ext (emb.map_smul c u.1)
          invFun := fun u => ⟨fun j => u.1 (i, j), (hemb_mem _).mpr (by
            have heq : emb (fun j => u.1 (i, j)) = u.1 := by
              ext ⟨j, a⟩
              by_cases hji : j = i
              · subst hji; simp [emb]
              · simp [emb, hji, u.2.2 (j, a) hji]
            rw [heq]; exact u.2)⟩
          left_inv := fun w => by ext j; simp [emb]
          right_inv := fun u => by
            ext ⟨j, a⟩
            by_cases hji : j = i
            · subst hji; simp [emb]
            · simp [emb, hji, u.2.2 (j, a) hji] }
      exact e.finrank_eq
    -- `Sᵢ = x₀ + Dᵢ` certifies `(f, x₀)`
    let Sᵢ : AffineSubspace (ZMod 2) (ι → ZMod 2) := AffineSubspace.mk' x₀ Dᵢ
    have hcertᵢ : IsParityCert f x₀ Sᵢ := by
      refine ⟨AffineSubspace.self_mem_mk' x₀ Dᵢ, fun x' hx' => ?_⟩
      rw [AffineSubspace.mem_mk'] at hx'
      obtain ⟨⟨v, hv⟩, hv_eq⟩ := hx'
      let y' : Fin k × ι → ZMod 2 := v + y₀
      have hy'S : y' ∈ S := AffineSubspace.vadd_mem_of_mem_direction hv hcert.1
      have hfy' : directSumFun k f y' = directSumFun k f y₀ := hcert.2 y' hy'S
      have hi_eq := congr_fun hfy' i
      have hx'_eq : (fun j => y' (i, j)) = x' := by
        ext j
        have hvj : v (i, j) = x' j - x₀ j := congr_fun hv_eq j
        change v (i, j) + x₀ j = x' j
        rw [hvj]
        abel
      simpa [directSumFun_apply, hx'_eq, y₀] using hi_eq
    have hcodᵢ : affineCodim Sᵢ = pureRank C i := by
      rw [affineCodim_eq_finrank_orth, AffineSubspace.direction_mk']
      exact hfinrank
    rw [← hx₀, ← hcodᵢ]
    exact Nat.sInf_le ⟨Sᵢ, hcertᵢ, le_rfl⟩
  calc
    k * parityCertComplexity f
      = ∑ _i : Fin k, parityCertComplexity f := by simp
    _ ≤ ∑ i : Fin k, pureRank C i := Finset.sum_le_sum fun i _ => hpure_le i
    _ ≤ Module.finrank (ZMod 2) C := sum_pureRank_le_finrank C
    _ = affineCodim S := (affineCodim_eq_finrank_orth S).symm
    _ = parityCertAt (directSumFun k f) y₀ := hcod
    _ ≤ parityCertComplexity (directSumFun k f) := parityCertAt_le_parityCertComplexity _ y₀

/-! ### Querying a Subspace Basis to Refine an Affine Subspace -/

/-- Helper: given a list of query vectors `L`, build a parity tree of depth `L.length` that
queries each vector in `L` and runs `leafTree` on the resulting intersection affine subspace. -/
private noncomputable def queryListTree (L : List (ι → ZMod 2))
    (A : AffineSubspace (ZMod 2) (ι → ZMod 2))
    (leafTree : AffineSubspace (ZMod 2) (ι → ZMod 2) → ParityTree ι β) : ParityTree ι β :=
  match L with
  | [] => leafTree A
  | a :: as =>
    ParityTree.node a
      (queryListTree as (A ⊓ ParityTree.parityHyperplane a 0) leafTree)
      (queryListTree as (A ⊓ ParityTree.parityHyperplane a 1) leafTree)

private theorem depth_queryListTree_le (L : List (ι → ZMod 2))
    (A : AffineSubspace (ZMod 2) (ι → ZMod 2))
    (leafTree : AffineSubspace (ZMod 2) (ι → ZMod 2) → ParityTree ι β) (d : ℕ)
    (hleaf : ∀ A' : AffineSubspace (ZMod 2) (ι → ZMod 2),
      A' ≤ A → (A' : Set (ι → ZMod 2)).Nonempty →
        A'.direction = A.direction ⊓ orthSub (Submodule.span (ZMod 2) {a | a ∈ L}) →
        (leafTree A').depth ≤ d)
    (hempty : ∀ A' : AffineSubspace (ZMod 2) (ι → ZMod 2),
      ¬(A' : Set (ι → ZMod 2)).Nonempty → (leafTree A').depth ≤ d) :
    (queryListTree L A leafTree).depth ≤ L.length + d := by
  induction L generalizing A with
  | nil =>
    simp only [queryListTree, List.length_nil, zero_add]
    by_cases hne : (A : Set (ι → ZMod 2)).Nonempty
    · refine hleaf A le_rfl hne ?_
      simp
    · exact hempty A hne
  | cons a as ih =>
    simp only [queryListTree, ParityTree.depth_node, List.length_cons]
    have hstep : ∀ b : ZMod 2,
        (queryListTree as (A ⊓ ParityTree.parityHyperplane a b) leafTree).depth ≤
          as.length + d := by
      intro b
      refine ih (A ⊓ ParityTree.parityHyperplane a b) fun A' hA' hne' hdir' => ?_
      refine hleaf A' (hA'.trans inf_le_left) hne' ?_
      obtain ⟨x₀, hx₀⟩ := hne'
      have hx₀_inf : x₀ ∈ A ⊓ ParityTree.parityHyperplane a b := hA' hx₀
      have hdir_inf : (A ⊓ ParityTree.parityHyperplane a b).direction =
          A.direction ⊓ (ParityTree.parityHyperplane a b).direction :=
        AffineSubspace.direction_inf_of_mem hx₀_inf.1 hx₀_inf.2
      have hH_dir := direction_parityHyperplane hx₀_inf.2
      have hspan : Submodule.span (ZMod 2) {v : ι → ZMod 2 | v ∈ a :: as} =
          Submodule.span (ZMod 2) {a} ⊔ Submodule.span (ZMod 2) {v | v ∈ as} := by
        rw [← Submodule.span_union]
        congr 1; ext v; simp
      rw [hdir', hdir_inf, hH_dir, hspan, orthSub_sup, inf_assoc]
    have h0 := hstep 0
    have h1 := hstep 1
    omega

private theorem eval_queryListTree (L : List (ι → ZMod 2))
    (A : AffineSubspace (ZMod 2) (ι → ZMod 2))
    (leafTree : AffineSubspace (ZMod 2) (ι → ZMod 2) → ParityTree ι β)
    (f : (ι → ZMod 2) → β)
    (hleaf : ∀ A' : AffineSubspace (ZMod 2) (ι → ZMod 2),
      A' ≤ A → (A' : Set (ι → ZMod 2)).Nonempty →
        A'.direction = A.direction ⊓ orthSub (Submodule.span (ZMod 2) {a | a ∈ L}) →
        ∀ x ∈ A', (leafTree A').eval x = f x) :
    ∀ x ∈ A, (queryListTree L A leafTree).eval x = f x := by
  induction L generalizing A with
  | nil =>
    intro x hx
    refine hleaf A le_rfl ⟨x, hx⟩ ?_ x hx
    simp
  | cons a as ih =>
    intro x hx
    simp only [queryListTree, ParityTree.eval_node]
    have hbranch : ∀ (b : ZMod 2) (hb : dotProduct a x = b),
        (queryListTree as (A ⊓ ParityTree.parityHyperplane a b) leafTree).eval x = f x := by
      intro b hb
      refine ih (A ⊓ ParityTree.parityHyperplane a b) (fun A' hA' hne' hdir' => ?_) x
        ⟨hx, (ParityTree.mem_parityHyperplane a b x).mpr hb⟩
      refine hleaf A' (hA'.trans inf_le_left) hne' ?_
      obtain ⟨x₀, hx₀⟩ := hne'
      have hx₀_inf : x₀ ∈ A ⊓ ParityTree.parityHyperplane a b := hA' hx₀
      have hdir_inf : (A ⊓ ParityTree.parityHyperplane a b).direction =
          A.direction ⊓ (ParityTree.parityHyperplane a b).direction :=
        AffineSubspace.direction_inf_of_mem hx₀_inf.1 hx₀_inf.2
      have hH_dir := direction_parityHyperplane hx₀_inf.2
      have hspan : Submodule.span (ZMod 2) {v : ι → ZMod 2 | v ∈ a :: as} =
          Submodule.span (ZMod 2) {a} ⊔ Submodule.span (ZMod 2) {v | v ∈ as} := by
        rw [← Submodule.span_union]
        congr 1; ext v; simp
      rw [hdir', hdir_inf, hH_dir, hspan, orthSub_sup, inf_assoc]
    rcases zmod2_eq_zero_or_one (dotProduct a x) with h0 | h1
    · simp only [h0, ↓reduceIte]
      exact hbranch 0 h0
    · have hne0 : dotProduct a x ≠ 0 := by rw [h1]; decide
      simp only [hne0, ↓reduceIte]
      exact hbranch 1 h1

/-- Helper: given subspaces `U ≤ D` of `ι → ZMod 2`, there is a list `L` of length
`dim D - dim U` such that `D ⊓ orthSub (span L) = U`. -/
private theorem exists_query_list_for_subspace (U D : Submodule (ZMod 2) (ι → ZMod 2))
    (hUD : U ≤ D) :
    ∃ L : List (ι → ZMod 2),
      L.length = Module.finrank (ZMod 2) D - Module.finrank (ZMod 2) U ∧
      D ⊓ orthSub (Submodule.span (ZMod 2) {a | a ∈ L}) = U := by
  have hle : orthSub D ≤ orthSub U := orthSub_antitone hUD
  -- Take a complement `K` of `orthSub D` inside `orthSub U` (viewed as submodules of `orthSub U`)
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl (orthSub D)
  set W : Submodule (ZMod 2) (ι → ZMod 2) := orthSub U ⊓ K
  have hsup : orthSub D ⊔ W = orthSub U := by
    apply le_antisymm
    · exact sup_le hle inf_le_left
    · intro z hz
      have hmem : z ∈ orthSub D ⊔ K := by rw [hK.codisjoint.eq_top]; trivial
      obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.mp hmem
      have hz₂U : z₂ ∈ orthSub U := by
        have hsub : z₁ + z₂ - z₁ ∈ orthSub U := (orthSub U).sub_mem hz (hle hz₁)
        simpa using hsub
      exact Submodule.add_mem_sup hz₁ ⟨hz₂U, hz₂⟩
  have hdisj : Disjoint (orthSub D) W := hK.disjoint.mono_right inf_le_right
  have hdimW :
      Module.finrank (ZMod 2) W = Module.finrank (ZMod 2) D - Module.finrank (ZMod 2) U := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (orthSub D) W
    rw [hsup, hdisj.eq_bot, finrank_bot, add_zero] at h1
    have hD := finrank_add_finrank_orthSub D
    have hU := finrank_add_finrank_orthSub U
    omega
  -- Extract a basis of `W` as a list of length `finrank W`
  let B := Module.finBasis (ZMod 2) W
  let L : List (ι → ZMod 2) := (List.finRange (Module.finrank (ZMod 2) W)).map fun i => (B i).1
  have hlen : L.length = Module.finrank (ZMod 2) D - Module.finrank (ZMod 2) U := by
    simp [L, hdimW]
  have hspanL : Submodule.span (ZMod 2) {a : ι → ZMod 2 | a ∈ L} = W := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro a ha
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      exact (B i).2
    · intro w hw
      have hrep := B.sum_repr ⟨w, hw⟩
      have hval : w = ∑ i : Fin (Module.finrank (ZMod 2) W), (B.repr ⟨w, hw⟩ i) • (B i).1 := by
        have hv := congr_arg (Submodule.subtype W) hrep
        rw [map_sum] at hv
        simp only [map_smul, Submodule.coe_subtype] at hv
        exact hv.symm
      rw [hval]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  refine ⟨L, hlen, ?_⟩
  rw [hspanL]
  have horth : orthSub (orthSub D ⊔ W) = orthSub (orthSub U) := congr_arg orthSub hsup
  rw [orthSub_sup, orthSub_orthSub, orthSub_orthSub] at horth
  exact horth

/-! ### Zhang–Shi Bound: `D(f) ≤ C(f)^2` -/

private theorem relCodim_le_affineCodim (A S : AffineSubspace (ZMod 2) (ι → ZMod 2)) :
    Module.finrank (ZMod 2) A.direction -
      Module.finrank (ZMod 2) ↥(A.direction ⊓ S.direction) ≤ affineCodim S := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq A.direction S.direction
  have hle : Module.finrank (ZMod 2) ↥(A.direction ⊔ S.direction) ≤ Fintype.card ι := by
    simpa [Module.finrank_pi_fintype, Module.finrank_self] using
      Submodule.finrank_le (A.direction ⊔ S.direction)
  simp only [affineCodim]
  omega

private theorem exists_tree_on_affine_zhang_shi (f : (ι → ZMod 2) → Bool) :
    ∀ (r₀ r₁ : ℕ) (A : AffineSubspace (ZMod 2) (ι → ZMod 2)),
      (∀ x ∈ A, f x = false →
        ∃ S : AffineSubspace (ZMod 2) (ι → ZMod 2),
          IsParityCert f x S ∧
          Module.finrank (ZMod 2) A.direction -
            Module.finrank (ZMod 2) ↥(A.direction ⊓ S.direction) ≤ r₀) →
      (∀ x ∈ A, f x = true →
        ∃ S : AffineSubspace (ZMod 2) (ι → ZMod 2),
          IsParityCert f x S ∧
          Module.finrank (ZMod 2) A.direction -
            Module.finrank (ZMod 2) ↥(A.direction ⊓ S.direction) ≤ r₁) →
      ∃ T : ParityTree ι Bool, T.depth ≤ r₀ * r₁ ∧ ∀ x ∈ A, T.eval x = f x := by
  intro r₀
  induction r₀ using Nat.strong_induction_on with
  | _ r₀ ih =>
    intro r₁ A h₀ h₁
    by_cases hall0 : ∀ x ∈ A, f x = false
    · exact ⟨ParityTree.leaf false, by simp, fun x hx => (hall0 x hx).symm⟩
    by_cases hall1 : ∀ x ∈ A, f x = true
    · exact ⟨ParityTree.leaf true, by simp, fun x hx => (hall1 x hx).symm⟩
    push Not at hall0 hall1
    obtain ⟨x₁, hx₁A, hx₁ne⟩ := hall0
    obtain ⟨x₀, hx₀A, hx₀ne⟩ := hall1
    have hx₁ : f x₁ = true := by cases h : f x₁ <;> simp_all
    have hx₀ : f x₀ = false := by cases h : f x₀ <;> simp_all
    -- First show `1 ≤ r₀`: if `r₀ = 0`, `x₀`'s certificate covers all of `A`, contradiction.
    have hr₀_pos : 1 ≤ r₀ := by
      by_contra! hr₀0
      have hr₀eq : r₀ = 0 := by omega
      obtain ⟨S₀, hcert₀, hcod₀⟩ := h₀ x₀ hx₀A hx₀
      have hdim_eq : Module.finrank (ZMod 2) ↥(A.direction ⊓ S₀.direction) =
          Module.finrank (ZMod 2) A.direction := by
        have hle := Submodule.finrank_mono (inf_le_left : A.direction ⊓ S₀.direction ≤ A.direction)
        omega
      have hinf_eq : A.direction ⊓ S₀.direction = A.direction :=
        Submodule.eq_of_le_of_finrank_eq inf_le_left hdim_eq
      have hdir_le : A.direction ≤ S₀.direction := inf_eq_left.mp hinf_eq
      have hx₁S₀ : x₁ ∈ S₀ := by
        have hv : x₁ - x₀ ∈ S₀.direction := hdir_le (AffineSubspace.vsub_mem_direction hx₁A hx₀A)
        have h := AffineSubspace.vadd_mem_of_mem_direction hv hcert₀.1
        simpa using h
      have := hcert₀.2 x₁ hx₁S₀
      rw [hx₁, hx₀] at this
      exact Bool.noConfusion this
    -- Query a basis for `U₁ = A.direction ⊓ S₁.direction`
    obtain ⟨S₁, hcert₁, hcod₁⟩ := h₁ x₁ hx₁A hx₁
    set U₁ : Submodule (ZMod 2) (ι → ZMod 2) := A.direction ⊓ S₁.direction
    obtain ⟨L, hLlen, hLdir⟩ := exists_query_list_for_subspace U₁ A.direction inf_le_left
    -- For each leaf subspace `A'` with `A'.direction = U₁`,
    -- build a subtree of depth `≤ (r₀ - 1) * r₁`.
    have hsub : ∀ A' : AffineSubspace (ZMod 2) (ι → ZMod 2),
        ∃ T' : ParityTree ι Bool,
          T'.depth ≤ (r₀ - 1) * r₁ ∧
          ((A' ≤ A ∧ (A' : Set (ι → ZMod 2)).Nonempty ∧ A'.direction = U₁) →
            ∀ x ∈ A', T'.eval x = f x) := by
      intro A'
      by_cases hcond : A' ≤ A ∧ (A' : Set (ι → ZMod 2)).Nonempty ∧ A'.direction = U₁
      · obtain ⟨hA'le, hne', hA'dir⟩ := hcond
        by_cases hhit : ∃ z, z ∈ A' ∧ z ∈ S₁
        · obtain ⟨z, hzA', hzS₁⟩ := hhit
          refine ⟨ParityTree.leaf true, by simp, fun _ x hx => ?_⟩
          have hxS₁ : x ∈ S₁ := by
            have hv : x - z ∈ S₁.direction := by
              have hv' : x - z ∈ A'.direction := AffineSubspace.vsub_mem_direction hx hzA'
              rw [hA'dir] at hv'
              exact hv'.2
            have h := AffineSubspace.vadd_mem_of_mem_direction hv hzS₁
            simpa using h
          have := hcert₁.2 x hxS₁
          rw [this, hx₁]
          rfl
        · -- Every `0`-input in `A'` has relative codimension strictly `< r₀`!
          push Not at hhit
          have h₀' : ∀ x ∈ A', f x = false →
              ∃ S : AffineSubspace (ZMod 2) (ι → ZMod 2),
                IsParityCert f x S ∧
                Module.finrank (ZMod 2) A'.direction -
                  Module.finrank (ZMod 2) ↥(A'.direction ⊓ S.direction) ≤ r₀ - 1 := by
            intro x hxA' hfx
            obtain ⟨S₀, hcert₀, hcod₀⟩ := h₀ x (hA'le hxA') hfx
            refine ⟨S₀, hcert₀, ?_⟩
            set V₀ : Submodule (ZMod 2) (ι → ZMod 2) := A.direction ⊓ S₀.direction
            have hsup_lt : U₁ ⊔ V₀ < A.direction := by
              refine lt_of_le_of_ne (sup_le inf_le_left inf_le_left) ?_
              intro heq
              have hv : x₁ - x ∈ U₁ ⊔ V₀ := by
                rw [heq]
                exact AffineSubspace.vsub_mem_direction hx₁A (hA'le hxA')
              obtain ⟨u, hu, v, hv₀, huv⟩ := Submodule.mem_sup.mp hv
              let z : ι → ZMod 2 := v + x
              have hzS₀ : z ∈ S₀ := AffineSubspace.vadd_mem_of_mem_direction hv₀.2 hcert₀.1
              have hz_eq : z = -u + x₁ := by
                have : x₁ - x = u + v := huv.symm
                have h1 : v + x = -u + x₁ := by
                  calc
                    v + x = -u + (u + v) + x := by abel
                    _ = -u + (x₁ - x) + x := by rw [← this]
                    _ = -u + x₁ := by abel
                exact h1
              have hzS₁ : z ∈ S₁ := by
                rw [hz_eq]
                exact AffineSubspace.vadd_mem_of_mem_direction (S₁.direction.neg_mem hu.2) hcert₁.1
              have hfz0 : f z = false := (hcert₀.2 z hzS₀).trans hfx
              have hfz1 : f z = true := (hcert₁.2 z hzS₁).trans hx₁
              rw [hfz0] at hfz1
              exact Bool.noConfusion hfz1
            have hfin_lt : Module.finrank (ZMod 2) ↥(U₁ ⊔ V₀) <
                Module.finrank (ZMod 2) A.direction :=
              Submodule.finrank_lt_finrank_of_lt hsup_lt
            have hmod := Submodule.finrank_sup_add_finrank_inf_eq U₁ V₀
            have hinf_eq : U₁ ⊓ V₀ = U₁ ⊓ S₀.direction := by
              ext w
              simp only [Submodule.mem_inf, U₁, V₀]
              tauto
            rw [hA'dir, ← hinf_eq]
            omega
          have h₁' : ∀ x ∈ A', f x = true →
              ∃ S : AffineSubspace (ZMod 2) (ι → ZMod 2),
                IsParityCert f x S ∧
                Module.finrank (ZMod 2) A'.direction -
                  Module.finrank (ZMod 2) ↥(A'.direction ⊓ S.direction) ≤ r₁ := by
            intro x hxA' hfx
            obtain ⟨S, hcert, hcod⟩ := h₁ x (hA'le hxA') hfx
            refine ⟨S, hcert, ?_⟩
            set V : Submodule (ZMod 2) (ι → ZMod 2) := A.direction ⊓ S.direction
            have hmod := Submodule.finrank_sup_add_finrank_inf_eq U₁ V
            have hle : Module.finrank (ZMod 2) ↥(U₁ ⊔ V) ≤ Module.finrank (ZMod 2) A.direction :=
              Submodule.finrank_mono (sup_le inf_le_left inf_le_left)
            have hinf_eq : U₁ ⊓ V = U₁ ⊓ S.direction := by
              ext w; simp only [Submodule.mem_inf, U₁, V]; tauto
            rw [hA'dir, ← hinf_eq]
            omega
          obtain ⟨T', hT'd, hT'ev⟩ := ih (r₀ - 1) (by omega) r₁ A' h₀' h₁'
          exact ⟨T', hT'd, fun _ => hT'ev⟩
      · exact ⟨ParityTree.leaf false, by simp, fun hc => (hcond hc).elim⟩
    choose leafTree hleaf_d hleaf_ev using hsub
    refine ⟨queryListTree L A leafTree, ?_, ?_⟩
    · have hd := depth_queryListTree_le L A leafTree ((r₀ - 1) * r₁)
        (fun A' _ _ _ => hleaf_d A') (fun A' _ => hleaf_d A')
      have hmul : r₁ + (r₀ - 1) * r₁ = r₀ * r₁ := by
        cases r₀ with
        | zero => omega
        | succ m => simp [Nat.succ_mul, add_comm]
      omega
    · refine eval_queryListTree L A leafTree f fun A' hA' hne' hdir' => ?_
      rw [hLdir] at hdir'
      exact hleaf_ev A' ⟨hA', hne', hdir'⟩

/-- **Zhang–Shi bound** ([ZS10]): `D(f) ≤ C(f)^2` for every Boolean function `f`. -/
theorem detComplexity_le_parityCertComplexity_sq (f : (ι → ZMod 2) → Bool) :
    detComplexity f ≤ parityCertComplexity f ^ 2 := by
  have hcert : ∀ b : Bool, ∀ x ∈ (⊤ : AffineSubspace (ZMod 2) (ι → ZMod 2)), f x = b →
      ∃ S : AffineSubspace (ZMod 2) (ι → ZMod 2),
        IsParityCert f x S ∧
        Module.finrank (ZMod 2) (⊤ : AffineSubspace (ZMod 2) (ι → ZMod 2)).direction -
          Module.finrank (ZMod 2)
            ↥((⊤ : AffineSubspace (ZMod 2) (ι → ZMod 2)).direction ⊓ S.direction) ≤
          parityCertComplexity f := by
    intro _ x _ _
    obtain ⟨S, hS, hcod⟩ := exists_parityCert_eq_parityCertAt f x
    refine ⟨S, hS, ?_⟩
    exact (relCodim_le_affineCodim ⊤ S).trans
      (hcod.le.trans (parityCertAt_le_parityCertComplexity f x))
  obtain ⟨T, hTd, hTev⟩ := exists_tree_on_affine_zhang_shi f
    (parityCertComplexity f) (parityCertComplexity f) ⊤ (hcert false) (hcert true)
  rw [sq]
  exact (detComplexity_le_depth fun x => hTev x trivial).trans hTd

/-! ### Tsang–Wong–Xie–Zhang Bound: `D(f) ≤ C(f) · ⌊log₂(spar(f))⌋` -/

/-- Fourier coefficient of `f` restricted to an affine subspace `A = x₀ + D` at character `z`,
computed relative to a basepoint `x₀ ∈ A`:
`coeffOn A x₀ f z = |D|⁻¹ ∑_{x ∈ A} boolToReal (f x) (-1)^{⟨z, x - x₀⟩}`. -/
private noncomputable def coeffOn (A : AffineSubspace (ZMod 2) (ι → ZMod 2))
    (x₀ : ι → ZMod 2) (f : (ι → ZMod 2) → Bool) (z : ι → ZMod 2) : ℝ :=
  let _ : DecidableEq ι := Classical.decEq ι
  let _ := Classical.propDecidable
  (Nat.card A.direction : ℝ)⁻¹ *
    ∑ x : ι → ZMod 2, if x ∈ A then boolToReal (f x) * zmod2Sign (dotProduct z (x - x₀)) else 0

/-- `coeffOn` depends only on the coset of `z` modulo `orthSub A.direction`. -/
private theorem coeffOn_eq_of_sub_mem_orthSub {A : AffineSubspace (ZMod 2) (ι → ZMod 2)}
    {x₀ : ι → ZMod 2} (hx₀ : x₀ ∈ A) (f : (ι → ZMod 2) → Bool) {z₁ z₂ : ι → ZMod 2}
    (hz : z₁ - z₂ ∈ orthSub A.direction) :
    coeffOn A x₀ f z₁ = coeffOn A x₀ f z₂ := by
  classical
  simp only [coeffOn]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with hx
  · congr 1
    have hdiff : dotProduct z₁ (x - x₀) = dotProduct z₂ (x - x₀) := by
      have h0 : dotProduct (z₁ - z₂) (x - x₀) = 0 :=
        hz (x - x₀) (AffineSubspace.vsub_mem_direction hx hx₀)
      rw [sub_dotProduct, sub_eq_zero] at h0
      exact h0
    rw [hdiff]
  · rfl

/-- Coset-level Fourier coefficient of `f` on `A = x₀ + D` at `q ∈ (ι → ZMod 2) ⧸ orthSub D`. -/
private noncomputable def cosetCoeff (A : AffineSubspace (ZMod 2) (ι → ZMod 2))
    (x₀ : ι → ZMod 2) (hx₀ : x₀ ∈ A) (f : (ι → ZMod 2) → Bool) :
    ((ι → ZMod 2) ⧸ orthSub A.direction) → ℝ :=
  Quotient.lift (coeffOn A x₀ f) fun _ _ h =>
    coeffOn_eq_of_sub_mem_orthSub hx₀ f ((Submodule.quotientRel_def _).mp h)

/-- Fourier sparsity of `f` restricted to a nonempty affine subspace `A`: number of nonzero
coset Fourier coefficients on `(ι → ZMod 2) ⧸ orthSub A.direction`. -/
private noncomputable def sparOn (A : AffineSubspace (ZMod 2) (ι → ZMod 2))
    (x₀ : ι → ZMod 2) (hx₀ : x₀ ∈ A) (f : (ι → ZMod 2) → Bool) : ℕ :=
  let _ : Finite ((ι → ZMod 2) ⧸ orthSub A.direction) := Quotient.finite _
  let _ : Fintype ((ι → ZMod 2) ⧸ orthSub A.direction) := Fintype.ofFinite _
  let _ := Classical.propDecidable
  (Finset.univ.filter fun q => cosetCoeff A x₀ hx₀ f q ≠ 0).card

private theorem sparOn_eq (A : AffineSubspace (ZMod 2) (ι → ZMod 2))
    (x₀ : ι → ZMod 2) (hx₀ : x₀ ∈ A) (f : (ι → ZMod 2) → Bool)
    [Fintype ((ι → ZMod 2) ⧸ orthSub A.direction)]
    [DecidablePred (fun q : (ι → ZMod 2) ⧸ orthSub A.direction =>
      cosetCoeff A x₀ hx₀ f q ≠ 0)] :
    sparOn A x₀ hx₀ f =
      (Finset.univ.filter fun q : (ι → ZMod 2) ⧸ orthSub A.direction =>
        cosetCoeff A x₀ hx₀ f q ≠ 0).card := by
  unfold sparOn
  exact congrArg Finset.card (by ext q; simp)

/-- Key Fourier restriction identity: if `A' ≤ A` with `x' ∈ A'` and `x₀ ∈ A`, then
`coeffOn A' x' f z = ∑_{q ∈ fiber(z)} cosetCoeff A x₀ f q * (-1)^{⟨rep(q), x' - x₀⟩}`. -/
private theorem coeffOn_subspace_sum {A A' : AffineSubspace (ZMod 2) (ι → ZMod 2)}
    (hA'le : A' ≤ A) {x₀ x' : ι → ZMod 2} (hx₀ : x₀ ∈ A) (hx' : x' ∈ A')
    (f : (ι → ZMod 2) → Bool) (z : ι → ZMod 2) :
    let _ : Finite ((ι → ZMod 2) ⧸ orthSub A.direction) := Quotient.finite _
    let _ : Fintype ((ι → ZMod 2) ⧸ orthSub A.direction) := Fintype.ofFinite _
    let _ := Classical.propDecidable
    coeffOn A' x' f z =
      ∑ q ∈ Finset.univ.filter (fun q : (ι → ZMod 2) ⧸ orthSub A.direction =>
          Submodule.Quotient.mk (p := orthSub A'.direction) (Quotient.out q) =
            Submodule.Quotient.mk (p := orthSub A'.direction) z),
        cosetCoeff A x₀ hx₀ f q * zmod2Sign (dotProduct (Quotient.out q) (x' - x₀)) := by
  classical
  let _ : Finite ((ι → ZMod 2) ⧸ orthSub A.direction) := Quotient.finite _
  let _ : Fintype ((ι → ZMod 2) ⧸ orthSub A.direction) := Fintype.ofFinite _
  -- Expand `boolToReal (f x)` on `A` via Fourier inversion over `ι → ZMod 2`
  have hcard_mul : ∀ D : Submodule (ZMod 2) (ι → ZMod 2),
      (Nat.card D : ℝ) * (Nat.card (orthSub D) : ℝ) = (2 : ℝ) ^ Fintype.card ι := fun D => by
    have hD : Nat.card D = 2 ^ Module.finrank (ZMod 2) D := by
      simpa [Nat.card_eq_fintype_card, ZMod.card] using
        Module.card_eq_pow_finrank (K := ZMod 2) (V := D)
    have hDp : Nat.card (orthSub D) = 2 ^ Module.finrank (ZMod 2) (orthSub D) := by
      simpa [Nat.card_eq_fintype_card, ZMod.card] using
        Module.card_eq_pow_finrank (K := ZMod 2) (V := orthSub D)
    have hrn := finrank_add_finrank_orthSub D
    exact_mod_cast (by rw [hD, hDp, ← pow_add, hrn] : Nat.card D * Nat.card (orthSub D) = _)
  -- First express `coeffOn B xB f w` in terms of global `fourierTransform (boolToReal ∘ f)`
  have hglobal : ∀ (B : AffineSubspace (ZMod 2) (ι → ZMod 2)) (xB : ι → ZMod 2), xB ∈ B →
      ∀ w : ι → ZMod 2,
        coeffOn B xB f w =
          ∑ u : ι → ZMod 2,
            if u ∈ orthSub B.direction then
              fourierTransform (boolToReal ∘ f) (w + u) * zmod2Sign (dotProduct (w + u) xB)
            else 0 := by
    intro B xB hxB w
    have hmemB : ∀ x, x ∈ B ↔ x - xB ∈ B.direction := fun x =>
      ⟨fun hx => AffineSubspace.vsub_mem_direction hx hxB,
        fun hx => by simpa using AffineSubspace.vadd_mem_of_mem_direction hx hxB⟩
    have hsum_char : ∀ y : ι → ZMod 2,
        (∑ x : ι → ZMod 2,
            if x ∈ B then zmod2Sign (dotProduct y x) * zmod2Sign (dotProduct w (x - xB)) else 0) =
          if y + w ∈ orthSub B.direction then
            zmod2Sign (dotProduct y xB) * (Nat.card B.direction : ℝ)
          else 0 := by
      intro y
      have hshift :
          (∑ x : ι → ZMod 2,
              if x ∈ B then zmod2Sign (dotProduct y x) * zmod2Sign (dotProduct w (x - xB)) else 0) =
            zmod2Sign (dotProduct y xB) *
              ∑ v : ι → ZMod 2,
                if v ∈ B.direction then zmod2Sign (dotProduct (y + w) v) else 0 := by
        rw [Finset.mul_sum]
        refine Fintype.sum_equiv (Equiv.subRight xB) _ _ fun x => ?_
        change (if x ∈ B then zmod2Sign (dotProduct y x) * zmod2Sign (dotProduct w (x - xB))
            else 0) =
          zmod2Sign (dotProduct y xB) *
            if x - xB ∈ B.direction then zmod2Sign (dotProduct (y + w) (x - xB)) else 0
        rw [hmemB]
        split_ifs
        · have hx : x = xB + (x - xB) := by abel
          conv_lhs => rw [hx, dotProduct_add, zmod2Sign_add]
          rw [add_dotProduct, zmod2Sign_add, mul_assoc, add_sub_cancel_left]
        · rw [mul_zero]
      rw [hshift, sum_zmod2Sign_submodule]
      have hz_iff : (∀ v ∈ B.direction, dotProduct (y + w) v = 0) ↔
          y + w ∈ orthSub B.direction := Iff.rfl
      by_cases hz : y + w ∈ orthSub B.direction
      · have hz1 : ∀ v ∈ B.direction, dotProduct (y + w) v = 0 := hz_iff.mpr hz
        simp only [hz, ↓reduceIte,
          show (∀ v ∈ B.direction, dotProduct (y + w) v = 0) ↔ True from iff_true_intro hz1]
      · have hz1 : ¬∀ v ∈ B.direction, dotProduct (y + w) v = 0 := fun h => hz (hz_iff.mp h)
        simp only [hz, ↓reduceIte,
          show (∀ v ∈ B.direction, dotProduct (y + w) v = 0) ↔ False from iff_false_intro hz1,
          mul_zero]
    simp only [coeffOn]
    have hinv :
        (∑ x : ι → ZMod 2,
            if x ∈ B then boolToReal (f x) * zmod2Sign (dotProduct w (x - xB)) else 0) =
          ∑ y : ι → ZMod 2, fourierTransform (boolToReal ∘ f) y *
            ∑ x : ι → ZMod 2,
              if x ∈ B then zmod2Sign (dotProduct y x) * zmod2Sign (dotProduct w (x - xB))
              else 0 := by
      calc
        ∑ x : ι → ZMod 2,
            (if x ∈ B then boolToReal (f x) * zmod2Sign (dotProduct w (x - xB)) else 0)
          = ∑ x : ι → ZMod 2, ∑ y : ι → ZMod 2,
              if x ∈ B then
                fourierTransform (boolToReal ∘ f) y * zmod2Sign (dotProduct y x) *
                  zmod2Sign (dotProduct w (x - xB))
              else 0 := by
              refine Finset.sum_congr rfl fun x _ => ?_
              split_ifs
              · rw [← Finset.sum_mul, fourier_inversion (boolToReal ∘ f) x]; rfl
              · simp
        _ = ∑ y : ι → ZMod 2, fourierTransform (boolToReal ∘ f) y *
              ∑ x : ι → ZMod 2,
                if x ∈ B then zmod2Sign (dotProduct y x) * zmod2Sign (dotProduct w (x - xB))
                else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              split_ifs <;> ring
    rw [hinv]
    simp_rw [hsum_char]
    have hcard_pos : (0 : ℝ) < (Nat.card B.direction : ℝ) := by
      have : 0 < Nat.card B.direction := Nat.card_pos
      exact_mod_cast this
    rw [Finset.mul_sum]
    have hcancel :
        (∑ y : ι → ZMod 2, (Nat.card B.direction : ℝ)⁻¹ *
            (fourierTransform (boolToReal ∘ f) y *
              if y + w ∈ orthSub B.direction then
                zmod2Sign (dotProduct y xB) * (Nat.card B.direction : ℝ)
              else 0)) =
          ∑ y : ι → ZMod 2,
            if y + w ∈ orthSub B.direction then
              fourierTransform (boolToReal ∘ f) y * zmod2Sign (dotProduct y xB)
            else 0 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs
      · field_simp [hcard_pos.ne']
      · ring
    rw [hcancel]
    -- Reindex `y ↦ y + w` (involution over `ZMod 2`!)
    refine Fintype.sum_equiv (Equiv.addRight w) _ _ fun y => ?_
    have hww : ∀ a : ι → ZMod 2, a + w + w = a := fun a => by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      ext i
      rcases zmod2_eq_zero_or_one (a i) with ha | ha <;>
        rcases zmod2_eq_zero_or_one (w i) with hw | hw <;>
        simp [ha, hw, h11]
    change (if y + w ∈ orthSub B.direction then
        fourierTransform (boolToReal ∘ f) y * zmod2Sign (dotProduct y xB) else 0) =
      if y + w ∈ orthSub B.direction then
        fourierTransform (boolToReal ∘ f) (w + (y + w)) *
          zmod2Sign (dotProduct (w + (y + w)) xB) else 0
    have hy : w + (y + w) = y := by
      rw [add_comm w, hww]
    rw [hy]
  -- Now partition `z + orthSub A'.direction` into cosets of `orthSub A.direction`!
  rw [hglobal A' x' hx' z]
  have hsub_orth : orthSub A.direction ≤ orthSub A'.direction :=
    orthSub_antitone (AffineSubspace.direction_le hA'le)
  -- Express each term `cosetCoeff A x₀ hx₀ f q * zmod2Sign (dotProduct q.out (x' - x₀))`
  -- as the sum over `v ∈ orthSub A.direction` of `f̂(q.out + v) * (-1)^{⟨q.out + v, x'⟩}`
  have hcoset : ∀ q : (ι → ZMod 2) ⧸ orthSub A.direction,
      cosetCoeff A x₀ hx₀ f q * zmod2Sign (dotProduct (Quotient.out q) (x' - x₀)) =
        ∑ y : ι → ZMod 2,
          if Submodule.Quotient.mk (p := orthSub A.direction) y = q then
            fourierTransform (boolToReal ∘ f) y * zmod2Sign (dotProduct y x')
          else 0 := by
    intro q
    have hq_eq : cosetCoeff A x₀ hx₀ f q = coeffOn A x₀ f (Quotient.out q) := by
      conv_lhs => rw [← Quotient.out_eq q]
      rfl
    rw [hq_eq, hglobal A x₀ hx₀ (Quotient.out q), Finset.sum_mul]
    -- Reindex `u ↦ Quotient.out q + u`
    have hbij :
        (∑ u : ι → ZMod 2,
            (if u ∈ orthSub A.direction then
              fourierTransform (boolToReal ∘ f) (Quotient.out q + u) *
                zmod2Sign (dotProduct (Quotient.out q + u) x₀)
            else 0) * zmod2Sign (dotProduct (Quotient.out q) (x' - x₀))) =
          ∑ y : ι → ZMod 2,
            if Quotient.out q + y ∈ orthSub A.direction then
              fourierTransform (boolToReal ∘ f) y * zmod2Sign (dotProduct y x')
            else 0 := by
      refine Fintype.sum_equiv (Equiv.addLeft (Quotient.out q)) _ _ fun u => ?_
      have h2 : ∀ a : ι → ZMod 2, Quotient.out q + (Quotient.out q + a) = a := fun a => by
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        ext i
        rcases zmod2_eq_zero_or_one (Quotient.out q i) with hq | hq <;>
          rcases zmod2_eq_zero_or_one (a i) with ha | ha <;>
          simp [hq, ha, h11]
      change ((if u ∈ orthSub A.direction then
          fourierTransform (boolToReal ∘ f) (Quotient.out q + u) *
            zmod2Sign (dotProduct (Quotient.out q + u) x₀)
        else 0) * zmod2Sign (dotProduct (Quotient.out q) (x' - x₀))) =
        if Quotient.out q + (Quotient.out q + u) ∈ orthSub A.direction then
          fourierTransform (boolToReal ∘ f) (Quotient.out q + u) *
            zmod2Sign (dotProduct (Quotient.out q + u) x') else 0
      rw [h2]
      split_ifs with hu
      · rw [mul_assoc]
        congr 1
        have hu0 : dotProduct u (x' - x₀) = 0 :=
          hu (x' - x₀) (AffineSubspace.vsub_mem_direction (hA'le hx') hx₀)
        have hdot : dotProduct (Quotient.out q + u) x' =
            dotProduct (Quotient.out q + u) x₀ + dotProduct (Quotient.out q) (x' - x₀) := by
          have hx'eq : x' = x₀ + (x' - x₀) := by abel
          conv_lhs =>
            rw [hx'eq, dotProduct_add, add_dotProduct (Quotient.out q) u (x' - x₀), hu0, add_zero]
        rw [hdot, zmod2Sign_add]
      · ring
    rw [hbij]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hiff : Quotient.out q + y ∈ orthSub A.direction ↔
        Submodule.Quotient.mk (p := orthSub A.direction) y = q := by
      have hqout : Submodule.Quotient.mk (p := orthSub A.direction) (Quotient.out q) = q :=
        Quotient.out_eq q
      conv_rhs => rw [← hqout]
      rw [Submodule.Quotient.eq]
      have hneg : y - Quotient.out q = Quotient.out q + y := by
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        ext i
        rcases zmod2_eq_zero_or_one (y i) with hy | hy <;>
          rcases zmod2_eq_zero_or_one (Quotient.out q i) with hq | hq <;>
          simp [hy, hq, h11]
      rw [hneg]
    simp [hiff]
  simp_rw [hcoset]
  -- Swap sums on the RHS and match `y ∈ z + orthSub A'.direction`
  rw [Finset.sum_comm]
  have hrhs :
      (∑ y : ι → ZMod 2,
          ∑ q ∈ Finset.univ.filter (fun q : (ι → ZMod 2) ⧸ orthSub A.direction =>
              Submodule.Quotient.mk (p := orthSub A'.direction) (Quotient.out q) =
                Submodule.Quotient.mk (p := orthSub A'.direction) z),
            if Submodule.Quotient.mk (p := orthSub A.direction) y = q then
              fourierTransform (boolToReal ∘ f) y * zmod2Sign (dotProduct y x')
            else 0) =
        ∑ y : ι → ZMod 2,
          if z + y ∈ orthSub A'.direction then
            fourierTransform (boolToReal ∘ f) y * zmod2Sign (dotProduct y x')
          else 0 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    let qy : (ι → ZMod 2) ⧸ orthSub A.direction := Submodule.Quotient.mk y
    have hmem_filt :
        qy ∈ Finset.univ.filter (fun q : (ι → ZMod 2) ⧸ orthSub A.direction =>
            Submodule.Quotient.mk (p := orthSub A'.direction) (Quotient.out q) =
              Submodule.Quotient.mk (p := orthSub A'.direction) z) ↔
          z + y ∈ orthSub A'.direction := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Submodule.Quotient.eq]
      have hdiff : Quotient.out qy - y ∈ orthSub A.direction := by
        have h := Quotient.out_eq qy
        exact (Submodule.Quotient.eq (p := orthSub A.direction)).mp h
      have hdiff' : Quotient.out qy - y ∈ orthSub A'.direction := hsub_orth hdiff
      have h2 : z + y = y - z := by
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        ext i
        rcases zmod2_eq_zero_or_one (z i) with hz | hz <;>
          rcases zmod2_eq_zero_or_one (y i) with hy | hy <;>
          simp [hz, hy, h11]
      rw [h2]
      constructor
      · intro h
        have hsub := (orthSub A'.direction).sub_mem h hdiff'
        have heq : (Quotient.out qy - z) - (Quotient.out qy - y) = y - z := by abel
        rwa [heq] at hsub
      · intro h
        have hadd := (orthSub A'.direction).add_mem h hdiff'
        have heq : (y - z) + (Quotient.out qy - y) = Quotient.out qy - z := by abel
        rwa [heq] at hadd
    by_cases hzy : z + y ∈ orthSub A'.direction
    · rw [Finset.sum_eq_single qy]
      · simp [qy, hzy]
      · intro q _ hne
        simp [qy, Ne.symm hne]
      · intro hnot
        exact (hnot (hmem_filt.mpr hzy)).elim
    · simp only [hzy, ↓reduceIte]
      refine Finset.sum_eq_zero fun q hq => ?_
      have hne : qy ≠ q := fun heq => hzy (hmem_filt.mp (heq ▸ hq))
      simp [qy, hne]
  rw [hrhs]
  -- Reindex `u ↦ z + u` on the LHS
  refine Fintype.sum_equiv (Equiv.addLeft z) _ _ fun u => ?_
  have h2 : ∀ a : ι → ZMod 2, z + (z + a) = a := fun a => by
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    ext i
    rcases zmod2_eq_zero_or_one (z i) with hz | hz <;>
      rcases zmod2_eq_zero_or_one (a i) with ha | ha <;>
      simp [hz, ha, h11]
  change (if u ∈ orthSub A'.direction then
      fourierTransform (boolToReal ∘ f) (z + u) * zmod2Sign (dotProduct (z + u) x') else 0) =
    if z + (z + u) ∈ orthSub A'.direction then
      fourierTransform (boolToReal ∘ f) (z + u) * zmod2Sign (dotProduct (z + u) x') else 0
  rw [h2]

/-- On any constant subspace `S` (`∀ x ∈ S, f x = c`), `coeffOn S x₀ f z = boolToReal c` at
`z ∈ orthSub S.direction` and `0` otherwise. -/
private theorem coeffOn_of_const {S : AffineSubspace (ZMod 2) (ι → ZMod 2)} {x₀ : ι → ZMod 2}
    (hx₀ : x₀ ∈ S) {f : (ι → ZMod 2) → Bool} {c : Bool} (hc : ∀ x ∈ S, f x = c)
    (z : ι → ZMod 2) [Decidable (z ∈ orthSub S.direction)] :
    coeffOn S x₀ f z = if z ∈ orthSub S.direction then boolToReal c else 0 := by
  classical
  have hmemS : ∀ x, x ∈ S ↔ x - x₀ ∈ S.direction := fun x =>
    ⟨fun hx => AffineSubspace.vsub_mem_direction hx hx₀,
      fun hx => by simpa using AffineSubspace.vadd_mem_of_mem_direction hx hx₀⟩
  simp only [coeffOn]
  have hsum :
      (∑ x : ι → ZMod 2,
          if x ∈ S then boolToReal (f x) * zmod2Sign (dotProduct z (x - x₀)) else 0) =
        boolToReal c *
          ∑ v : ι → ZMod 2, if v ∈ S.direction then zmod2Sign (dotProduct z v) else 0 := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.subRight x₀) _ _ fun x => ?_
    change (if x ∈ S then boolToReal (f x) * zmod2Sign (dotProduct z (x - x₀)) else 0) =
      boolToReal c * if x - x₀ ∈ S.direction then zmod2Sign (dotProduct z (x - x₀)) else 0
    by_cases hx : x ∈ S
    · simp [hx, (hmemS x).mp hx, hc x hx]
    · simp [hx, (hmemS x).not.mp hx]
  rw [hsum, sum_zmod2Sign_submodule]
  have hz_iff : (∀ v ∈ S.direction, dotProduct z v = 0) ↔ z ∈ orthSub S.direction := Iff.rfl
  have hcard_pos : (0 : ℝ) < (Nat.card S.direction : ℝ) := by
    have : 0 < Nat.card S.direction := Nat.card_pos
    exact_mod_cast this
  by_cases hz : z ∈ orthSub S.direction
  · have hz1 : ∀ v ∈ S.direction, dotProduct z v = 0 := hz_iff.mpr hz
    simp only [hz, ↓reduceIte, show (∀ v ∈ S.direction, dotProduct z v = 0) ↔ True from
      iff_true_intro hz1]
    field_simp [hcard_pos.ne']
  · have hz1 : ¬∀ v ∈ S.direction, dotProduct z v = 0 := fun h => hz (hz_iff.mp h)
    simp [hz, hz1]

/-- Key halving lemma for Tsang–Wong–Xie–Zhang: if `f` is non-constant on `A`, `S` is a parity
certificate for `(f, x₀)` with `x₀ ∈ A`, and `A' ≤ A` is any nonempty coset of
`A.direction ⊓ S.direction`, then `2 * sparOn A' f ≤ sparOn A f`. -/
private theorem two_mul_sparOn_le {A A' S : AffineSubspace (ZMod 2) (ι → ZMod 2)}
    (hA'le : A' ≤ A) {x₀ x' : ι → ZMod 2} (hx₀ : x₀ ∈ A) (hx' : x' ∈ A')
    {f : (ι → ZMod 2) → Bool} (hnc : ∃ y₁ ∈ A, ∃ y₂ ∈ A, f y₁ ≠ f y₂)
    (hcert : IsParityCert f x₀ S)
    (hA'dir : A'.direction = A.direction ⊓ S.direction) :
    2 * sparOn A' x' hx' f ≤ sparOn A x₀ hx₀ f := by
  classical
  let _ : Finite ((ι → ZMod 2) ⧸ orthSub A.direction) := Quotient.finite _
  let _ : Finite ((ι → ZMod 2) ⧸ orthSub A'.direction) := Quotient.finite _
  let _ : Fintype ((ι → ZMod 2) ⧸ orthSub A.direction) := Fintype.ofFinite _
  let _ : Fintype ((ι → ZMod 2) ⧸ orthSub A'.direction) := Fintype.ofFinite _
  -- Let `S_A = A ⊓ S` (nonempty since `x₀ ∈ A ⊓ S`, and `S_A.direction = A'.direction`!)
  let SA : AffineSubspace (ZMod 2) (ι → ZMod 2) := A ⊓ S
  have hx₀SA : x₀ ∈ SA := ⟨hx₀, hcert.1⟩
  have hSAdir : SA.direction = A'.direction := by
    rw [AffineSubspace.direction_inf_of_mem hx₀SA.1 hx₀SA.2, hA'dir]
  have hSAle : SA ≤ A := inf_le_left
  -- Natural projection `π` from `⧸ orthSub A.direction` to `⧸ orthSub A'.direction`
  let π : ((ι → ZMod 2) ⧸ orthSub A.direction) → ((ι → ZMod 2) ⧸ orthSub A'.direction) :=
    fun q => Submodule.Quotient.mk (p := orthSub A'.direction) (Quotient.out q)
  set suppA := Finset.univ.filter fun q : (ι → ZMod 2) ⧸ orthSub A.direction =>
    cosetCoeff A x₀ hx₀ f q ≠ 0
  set suppA' := Finset.univ.filter fun q' : (ι → ZMod 2) ⧸ orthSub A'.direction =>
    cosetCoeff A' x' hx' f q' ≠ 0
  -- Show each fiber `suppA.filter (fun q => π q = q')` for `q' ∈ suppA'` has card ≥ 2!
  have hfiber : ∀ q' ∈ suppA', 2 ≤ (suppA.filter fun q => π q = q').card := by
    intro q' hq'
    have hq'ne : cosetCoeff A' x' hx' f q' ≠ 0 := (Finset.mem_filter.mp hq').2
    set z : ι → ZMod 2 := Quotient.out q'
    have hzq' : Submodule.Quotient.mk (p := orthSub A'.direction) z = q' := Quotient.out_eq q'
    -- `coeffOn A' x' f z = cosetCoeff A' x' hx' f q' ≠ 0`, so fiber has ≥ 1 element `q₁ ∈ suppA`
    have hsumA' := coeffOn_subspace_sum hA'le hx₀ hx' f z
    have hcoeffA' : coeffOn A' x' f z = cosetCoeff A' x' hx' f q' := by
      rw [← hzq']; rfl
    rw [hcoeffA', hzq'] at hsumA'
    have hex1 : ∃ q₁ ∈ suppA, π q₁ = q' := by
      by_contra! hnone
      apply hq'ne
      rw [hsumA']
      refine Finset.sum_eq_zero fun q hq => ?_
      have hπq : π q = q' := (Finset.mem_filter.mp hq).2
      have h0 : cosetCoeff A x₀ hx₀ f q = 0 := by
        by_contra hne
        exact hnone q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hne⟩) hπq
      simp [h0]
    -- Also evaluate `coeffOn SA x₀ f z` via `coeffOn_subspace_sum` AND `coeffOn_of_const`!
    have hsumSA := coeffOn_subspace_sum hSAle hx₀ hx₀SA f z
    have hconstSA := coeffOn_of_const hx₀SA (fun x hx => hcert.2 x hx.2) z
    rw [hSAdir] at hsumSA hconstSA
    rw [hzq'] at hsumSA
    by_cases hq'0 : q' = 0
    · -- Case `q' = 0`: `coeff(A, x₀, f, 0) ∈ (0, 1)` while `coeff(SA, x₀, f, 0) ∈ {0, 1}`!
      let q0 : (ι → ZMod 2) ⧸ orthSub A.direction := 0
      have hπq0 : π q0 = q' := by
        rw [hq'0]
        change Submodule.Quotient.mk (p := orthSub A'.direction) (Quotient.out q0) = 0
        have hout : Quotient.out q0 ∈ orthSub A.direction :=
          (Submodule.Quotient.mk_eq_zero _).mp (Quotient.out_eq q0)
        rw [Submodule.Quotient.mk_eq_zero]
        exact orthSub_antitone (AffineSubspace.direction_le hA'le) hout
      have h0_lt : 0 < cosetCoeff A x₀ hx₀ f q0 ∧ cosetCoeff A x₀ hx₀ f q0 < 1 := by
        have hval : cosetCoeff A x₀ hx₀ f q0 = coeffOn A x₀ f 0 := rfl
        rw [hval]
        simp only [coeffOn, zero_dotProduct, zmod2Sign_zero, mul_one]
        obtain ⟨y₁, hy₁A, y₂, hy₂A, hyne⟩ := hnc
        have hcard_pos : (0 : ℝ) < (Nat.card A.direction : ℝ) := by
          have : 0 < Nat.card A.direction := Nat.card_pos; exact_mod_cast this
        have hcard_sum :
            (∑ x : ι → ZMod 2, if x ∈ A then (1 : ℝ) else 0) = (Nat.card A.direction : ℝ) := by
          have hmemA : ∀ x, x ∈ A ↔ x - x₀ ∈ A.direction := fun x =>
            ⟨fun hx => AffineSubspace.vsub_mem_direction hx hx₀,
              fun hx => by simpa using AffineSubspace.vadd_mem_of_mem_direction hx hx₀⟩
          have hbij :
              (∑ x : ι → ZMod 2, if x ∈ A then (1 : ℝ) else 0) =
                ∑ v : ι → ZMod 2, if v ∈ A.direction then (1 : ℝ) else 0 :=
            Fintype.sum_equiv (Equiv.subRight x₀) _ _ fun x => by simp [hmemA x]
          rw [hbij, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 1; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        have hhas1 : ∃ y ∈ A, f y = true := by
          cases h1 : f y₁ <;> cases h2 : f y₂
          · exact (hyne (h1.trans h2.symm)).elim
          · exact ⟨y₂, hy₂A, h2⟩
          · exact ⟨y₁, hy₁A, h1⟩
          · exact ⟨y₁, hy₁A, h1⟩
        have hhas0 : ∃ y ∈ A, f y = false := by
          cases h1 : f y₁ <;> cases h2 : f y₂
          · exact ⟨y₁, hy₁A, h1⟩
          · exact ⟨y₁, hy₁A, h1⟩
          · exact ⟨y₂, hy₂A, h2⟩
          · exact (hyne (h1.trans h2.symm)).elim
        obtain ⟨yt, hytA, hft⟩ := hhas1
        obtain ⟨yf, hyfA, hff⟩ := hhas0
        constructor
        · refine mul_pos (inv_pos.mpr hcard_pos) ?_
          have hle : (1 : ℝ) ≤ ∑ x : ι → ZMod 2, if x ∈ A then boolToReal (f x) else 0 := by
            calc
              (1 : ℝ) = if yt ∈ A then boolToReal (f yt) else 0 := by simp [hytA, hft, boolToReal]
              _ ≤ ∑ x : ι → ZMod 2, if x ∈ A then boolToReal (f x) else 0 :=
                Finset.single_le_sum
                  (f := fun x : ι → ZMod 2 => if x ∈ A then boolToReal (f x) else 0)
                  (fun x _ => by split_ifs <;> cases f x <;> norm_num [boolToReal])
                  (Finset.mem_univ yt)
          linarith
        · rw [inv_mul_lt_iff₀ hcard_pos, mul_one, ← hcard_sum]
          refine Finset.sum_lt_sum (fun x _ => ?_) ⟨yf, Finset.mem_univ yf, ?_⟩
          · split_ifs <;> cases f x <;> norm_num [boolToReal]
          · simp [hyfA, hff, boolToReal]
      have hq0_mem : q0 ∈ suppA.filter fun q => π q = q' :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ q0, h0_lt.1.ne'⟩, hπq0⟩
      -- Show there is another `q₂ ≠ q0` in `suppA.filter (π · = q')`
      have hex2 : ∃ q₂ ∈ suppA.filter (fun q => π q = q'), q₂ ≠ q0 := by
        by_contra! hall
        have hz_orth : z ∈ orthSub A'.direction := by
          rw [← Submodule.Quotient.mk_eq_zero, hzq', hq'0]
        simp only [hz_orth, ↓reduceIte] at hconstSA
        have honly :
            (∑ q ∈ Finset.univ.filter (fun q : (ι → ZMod 2) ⧸ orthSub A.direction => π q = q'),
                cosetCoeff A x₀ hx₀ f q * zmod2Sign (dotProduct (Quotient.out q) (x₀ - x₀))) =
              cosetCoeff A x₀ hx₀ f q0 := by
          rw [Finset.sum_eq_single q0]
          · simp
          · intro q hq hne
            have h0 : cosetCoeff A x₀ hx₀ f q = 0 := by
              by_contra hqne
              exact hne (hall q (Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqne⟩, (Finset.mem_filter.mp hq).2⟩))
            simp [h0]
          · intro hnot
            exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ q0, hπq0⟩)).elim
        have heq : cosetCoeff A x₀ hx₀ f q0 = boolToReal (f x₀) := by
          have h := hconstSA.symm.trans hsumSA
          rw [honly] at h
          exact h.symm
        cases hfx₀ : f x₀ <;> simp [hfx₀, boolToReal] at heq <;> linarith
      obtain ⟨q₂, hq₂_mem, hq₂ne⟩ := hex2
      have hsub2 : ({q0, q₂} : Finset _) ⊆ suppA.filter fun q => π q = q' := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl <;> assumption
      calc
        2 = ({q0, q₂} : Finset _).card := (Finset.card_pair (Ne.symm hq₂ne)).symm
        _ ≤ (suppA.filter fun q => π q = q').card := Finset.card_le_card hsub2
    · -- Case `q' ≠ 0`: `coeff(SA, x₀, f, z) = 0`, while `q₁ ∈ suppA` has `π q₁ = q'`
      obtain ⟨q₁, hq₁_supp, hπq₁⟩ := hex1
      have hq₁_mem : q₁ ∈ suppA.filter fun q => π q = q' :=
        Finset.mem_filter.mpr ⟨hq₁_supp, hπq₁⟩
      have hz_nmem : z ∉ orthSub A'.direction := fun hm =>
        hq'0 (hzq'.symm.trans ((Submodule.Quotient.mk_eq_zero _).mpr hm))
      simp only [hz_nmem, ↓reduceIte] at hconstSA
      have hex2 : ∃ q₂ ∈ suppA.filter (fun q => π q = q'), q₂ ≠ q₁ := by
        by_contra! hall
        have honly :
            (∑ q ∈ Finset.univ.filter (fun q : (ι → ZMod 2) ⧸ orthSub A.direction => π q = q'),
                cosetCoeff A x₀ hx₀ f q * zmod2Sign (dotProduct (Quotient.out q) (x₀ - x₀))) =
              cosetCoeff A x₀ hx₀ f q₁ := by
          rw [Finset.sum_eq_single q₁]
          · simp
          · intro q hq hne
            have h0 : cosetCoeff A x₀ hx₀ f q = 0 := by
              by_contra hqne
              exact hne (hall q (Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqne⟩, (Finset.mem_filter.mp hq).2⟩))
            simp [h0]
          · intro hnot
            exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ q₁, hπq₁⟩)).elim
        have heq : cosetCoeff A x₀ hx₀ f q₁ = 0 := by
          have h := hconstSA.symm.trans hsumSA
          rw [honly] at h
          exact h.symm
        exact (Finset.mem_filter.mp hq₁_supp).2 heq
      obtain ⟨q₂, hq₂_mem, hq₂ne⟩ := hex2
      have hsub2 : ({q₁, q₂} : Finset _) ⊆ suppA.filter fun q => π q = q' := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl <;> assumption
      calc
        2 = ({q₁, q₂} : Finset _).card := (Finset.card_pair (Ne.symm hq₂ne)).symm
        _ ≤ (suppA.filter fun q => π q = q').card := Finset.card_le_card hsub2
  -- Sum fiber sizes over `q' ∈ suppA'`
  calc
    2 * sparOn A' x' hx' f
      = ∑ _q' ∈ suppA', 2 := by rw [sparOn_eq]; simp [suppA', mul_comm]
    _ ≤ ∑ q' ∈ suppA', (suppA.filter fun q => π q = q').card :=
        Finset.sum_le_sum hfiber
    _ = (suppA'.biUnion fun q' => suppA.filter fun q => π q = q').card := by
        rw [Finset.card_biUnion]
        intro q₁ _ q₂ _ hne
        exact Finset.disjoint_left.mpr fun q h₁ h₂ =>
          hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
    _ ≤ suppA.card :=
        Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
    _ = sparOn A x₀ hx₀ f := by simp only [suppA, sparOn_eq]

private theorem exists_tree_on_affine_tsang (f : (ι → ZMod 2) → Bool) :
    ∀ (s : ℕ) (A : AffineSubspace (ZMod 2) (ι → ZMod 2)) (x₀ : ι → ZMod 2) (hx₀ : x₀ ∈ A),
      sparOn A x₀ hx₀ f ≤ s →
      ∃ T : ParityTree ι Bool,
        T.depth ≤ parityCertComplexity f * Nat.log 2 s ∧ ∀ x ∈ A, T.eval x = f x := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro A x₀ hx₀ hspar
    by_cases hconst : ∀ y ∈ A, f y = f x₀
    · exact ⟨ParityTree.leaf (f x₀), by simp, fun y hy => (hconst y hy).symm⟩
    · push Not at hconst
      obtain ⟨y₁, hy₁A, hy₁ne⟩ := hconst
      have hnc : ∃ a ∈ A, ∃ b ∈ A, f a ≠ f b := ⟨y₁, hy₁A, x₀, hx₀, hy₁ne⟩
      -- Note `2 ≤ sparOn A x₀ hx₀ f ≤ s`!
      obtain ⟨S, hcert, hcod⟩ := exists_parityCert_eq_parityCertAt f x₀
      set U : Submodule (ZMod 2) (ι → ZMod 2) := A.direction ⊓ S.direction
      have hcod_le : Module.finrank (ZMod 2) A.direction - Module.finrank (ZMod 2) U ≤
          parityCertComplexity f :=
        (relCodim_le_affineCodim A S).trans
          (hcod.le.trans (parityCertAt_le_parityCertComplexity f x₀))
      obtain ⟨L, hLlen, hLdir⟩ := exists_query_list_for_subspace U A.direction inf_le_left
      -- Show `2 ≤ s`: pick `yt ∈ A` with `f yt = true`, so `sparOn ≥ 1` on its leaf.
      have hs2 : 2 ≤ s := by
        classical
        have hhas1 : ∃ yt ∈ A, f yt = true := by
          cases h1 : f y₁ <;> cases h2 : f x₀
          · exact (hy₁ne (h1.trans h2.symm)).elim
          · exact ⟨x₀, hx₀, h2⟩
          · exact ⟨y₁, hy₁A, h1⟩
          · exact ⟨y₁, hy₁A, h1⟩
        obtain ⟨yt, hytA, hft⟩ := hhas1
        let A₁ : AffineSubspace (ZMod 2) (ι → ZMod 2) := AffineSubspace.mk' yt U
        have hytA₁ : yt ∈ A₁ := AffineSubspace.self_mem_mk' yt U
        have hA₁le : A₁ ≤ A := by
          intro w hw
          rw [AffineSubspace.mem_mk'] at hw
          have := AffineSubspace.vadd_mem_of_mem_direction hw.1 hytA
          simpa using this
        have hA₁dir : A₁.direction = U := AffineSubspace.direction_mk' yt U
        have hpos1 : 1 ≤ sparOn A₁ yt hytA₁ f := by
          let _ : Finite ((ι → ZMod 2) ⧸ orthSub A₁.direction) := Quotient.finite _
          let _ : Fintype ((ι → ZMod 2) ⧸ orthSub A₁.direction) := Fintype.ofFinite _
          have h0pos : 0 < cosetCoeff A₁ yt hytA₁ f 0 := by
            change 0 < coeffOn A₁ yt f 0
            simp only [coeffOn, zero_dotProduct, zmod2Sign_zero, mul_one]
            have hcard_pos : (0 : ℝ) < (Nat.card A₁.direction : ℝ) := by
              have : 0 < Nat.card A₁.direction := Nat.card_pos; exact_mod_cast this
            refine mul_pos (inv_pos.mpr hcard_pos) ?_
            have hle : (1 : ℝ) ≤ ∑ x : ι → ZMod 2, if x ∈ A₁ then boolToReal (f x) else 0 := by
              calc
                (1 : ℝ) = if yt ∈ A₁ then boolToReal (f yt) else 0 := by
                  simp [hytA₁, hft, boolToReal]
                _ ≤ ∑ x : ι → ZMod 2, if x ∈ A₁ then boolToReal (f x) else 0 :=
                  Finset.single_le_sum
                    (f := fun x : ι → ZMod 2 => if x ∈ A₁ then boolToReal (f x) else 0)
                    (fun x _ => by split_ifs <;> cases f x <;> norm_num [boolToReal])
                    (Finset.mem_univ yt)
            linarith
          have hmem : (0 : (ι → ZMod 2) ⧸ orthSub A₁.direction) ∈
              Finset.univ.filter (fun q => cosetCoeff A₁ yt hytA₁ f q ≠ 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ 0, h0pos.ne'⟩
          rw [sparOn_eq]
          exact Finset.card_pos.mpr ⟨0, hmem⟩
        have h2 := two_mul_sparOn_le hA₁le hx₀ hytA₁ hnc hcert hA₁dir
        omega
      -- Build subtrees for every leaf `A'` with depth `≤ C(f) * Nat.log 2 (s / 2)`
      have hsub : ∀ A' : AffineSubspace (ZMod 2) (ι → ZMod 2),
          ∃ T' : ParityTree ι Bool,
            T'.depth ≤ parityCertComplexity f * Nat.log 2 (s / 2) ∧
            ((A' ≤ A ∧ (A' : Set (ι → ZMod 2)).Nonempty ∧ A'.direction = U) →
              ∀ x ∈ A', T'.eval x = f x) := by
        intro A'
        by_cases hcond : A' ≤ A ∧ (A' : Set (ι → ZMod 2)).Nonempty ∧ A'.direction = U
        · obtain ⟨hA'le, ⟨x', hx'⟩, hA'dir⟩ := hcond
          have hhalf : sparOn A' x' hx' f ≤ s / 2 := by
            have h2 := two_mul_sparOn_le hA'le hx₀ hx' hnc hcert hA'dir
            omega
          obtain ⟨T', hT'd, hT'ev⟩ := ih (s / 2) (by omega) A' x' hx' hhalf
          exact ⟨T', hT'd, fun _ => hT'ev⟩
        · exact ⟨ParityTree.leaf false, by simp, fun hc => (hcond hc).elim⟩
      choose leafTree hleaf_d hleaf_ev using hsub
      refine ⟨queryListTree L A leafTree, ?_, ?_⟩
      · have hd := depth_queryListTree_le L A leafTree
          (parityCertComplexity f * Nat.log 2 (s / 2))
          (fun A' _ _ _ => hleaf_d A') (fun A' _ => hleaf_d A')
        have hlog : Nat.log 2 (s / 2) + 1 = Nat.log 2 s := by
          rw [Nat.log_of_one_lt_of_le (by norm_num) hs2]
        calc
          (queryListTree L A leafTree).depth
            ≤ L.length + parityCertComplexity f * Nat.log 2 (s / 2) := hd
          _ ≤ parityCertComplexity f + parityCertComplexity f * Nat.log 2 (s / 2) := by omega
          _ = parityCertComplexity f * (Nat.log 2 (s / 2) + 1) := by ring
          _ = parityCertComplexity f * Nat.log 2 s := by rw [hlog]
      · refine eval_queryListTree L A leafTree f fun A' hA' hne' hdir' => ?_
        rw [hLdir] at hdir'
        exact hleaf_ev A' ⟨hA', hne', hdir'⟩

/-- **Tsang–Wong–Xie–Zhang bound** ([Tsang2013]): `D(f) ≤ C(f) · ⌊log₂(spar(f))⌋` for every
Boolean function `f`. -/
theorem detComplexity_le_parityCertComplexity_mul_log_spar (f : (ι → ZMod 2) → Bool) :
    detComplexity f ≤ parityCertComplexity f * Nat.log 2 (fourierSparsity f) := by
  classical
  have hspar_top : sparOn (⊤ : AffineSubspace (ZMod 2) (ι → ZMod 2)) 0 trivial f =
      fourierSparsity f := by
    let _ : Finite ((ι → ZMod 2) ⧸ orthSub (⊤ : AffineSubspace (ZMod 2) (ι → ZMod 2)).direction) :=
      Quotient.finite _
    let _ : Fintype ((ι → ZMod 2) ⧸ orthSub (⊤ : AffineSubspace (ZMod 2) (ι → ZMod 2)).direction) :=
      Fintype.ofFinite _
    have horth : orthSub (⊤ : AffineSubspace (ZMod 2) (ι → ZMod 2)).direction = ⊥ := by
      rw [AffineSubspace.direction_top, orthSub_top]
    let e : (ι → ZMod 2) ≃ ((ι → ZMod 2) ⧸
        orthSub (⊤ : AffineSubspace (ZMod 2) (ι → ZMod 2)).direction) :=
      Equiv.ofBijective Submodule.Quotient.mk ⟨by
        intro a b hab
        have h := (Submodule.Quotient.eq _).mp hab
        rw [horth, Submodule.mem_bot, sub_eq_zero] at h
        exact h, Submodule.Quotient.mk_surjective _⟩
    have hcoeff_eq : ∀ z : ι → ZMod 2,
        cosetCoeff (⊤ : AffineSubspace (ZMod 2) (ι → ZMod 2)) 0 trivial f (e z) =
          fourierTransform (boolToReal ∘ f) z := by
      intro z
      change coeffOn ⊤ 0 f z = fourierTransform (boolToReal ∘ f) z
      rw [fourierTransform_eq]
      simp only [coeffOn, AffineSubspace.mem_top, ↓reduceIte, sub_zero, Function.comp_apply]
      have hcard : (Nat.card (⊤ : AffineSubspace (ZMod 2) (ι → ZMod 2)).direction : ℝ) =
          (2 : ℝ) ^ Fintype.card ι := by
        have h1 : Nat.card (⊤ : AffineSubspace (ZMod 2) (ι → ZMod 2)).direction =
            2 ^ Fintype.card ι := by
          rw [Nat.card_eq_fintype_card]
          have hbij := Fintype.card_of_bijective
            (f := fun v : (⊤ : AffineSubspace (ZMod 2) (ι → ZMod 2)).direction => v.1)
            ⟨fun a b h => Subtype.ext h,
              fun v => ⟨⟨v, by rw [AffineSubspace.direction_top]; trivial⟩, rfl⟩⟩
          rw [hbij]
          simp [ZMod.card]
        exact_mod_cast h1
      rw [hcard, inv_pow]
      congr 1
      refine Finset.sum_congr rfl fun x _ => by rw [dotProduct_comm]
    refine (sparOn_eq _ _ _ _).trans (Eq.trans ?_ (fourierSparsity_eq _).symm)
    refine Finset.card_bij (fun q _ => e.symm q) ?_ ?_ ?_
    · intro q hq
      have hne := (Finset.mem_filter.mp hq).2
      rw [← e.apply_symm_apply q, hcoeff_eq] at hne
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    · intro a _ b _ hab
      exact e.symm.injective hab
    · intro z hz
      have hne := (Finset.mem_filter.mp hz).2
      exact ⟨e z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hcoeff_eq]; exact hne⟩, by simp⟩
  obtain ⟨T, hTd, hTev⟩ :=
    exists_tree_on_affine_tsang f (fourierSparsity f) ⊤ 0 trivial hspar_top.le
  exact (detComplexity_le_depth fun x => hTev x trivial).trans hTd

/-- **Theorem (`theorem:deterministic_direct_sums`)**: For every Boolean function
`f : (ι → ZMod 2) → Bool` and every `k : ℕ`:
1. `D(f^k) ≥ k · √D(f)`.
2. If `f` has `fourierSparsity f ≥ 2` (equivalently, `f` is non-constant), then
   `D(f^k) ≥ k · D(f) / log₂(spar(f))`. -/
theorem deterministic_direct_sums (f : (ι → ZMod 2) → Bool) (k : ℕ) :
    (k : ℝ) * Real.sqrt (detComplexity f : ℝ) ≤ (detComplexity (directSumFun k f) : ℝ) ∧
      (2 ≤ fourierSparsity f →
        (k : ℝ) * ((detComplexity f : ℝ) / Real.logb 2 (fourierSparsity f : ℝ)) ≤
          (detComplexity (directSumFun k f) : ℝ)) := by
  have hC : k * parityCertComplexity f ≤ detComplexity (directSumFun k f) :=
    (direct_sum_for_C f k).trans (parityCertComplexity_le_detComplexity (directSumFun k f))
  have hC_real : (k : ℝ) * (parityCertComplexity f : ℝ) ≤
      (detComplexity (directSumFun k f) : ℝ) := by
    exact_mod_cast hC
  constructor
  · have hsq : (detComplexity f : ℝ) ≤ (parityCertComplexity f : ℝ) ^ 2 := by
      exact_mod_cast detComplexity_le_parityCertComplexity_sq f
    have hsqrt : Real.sqrt (detComplexity f : ℝ) ≤ (parityCertComplexity f : ℝ) := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg (parityCertComplexity f))]
      exact Real.sqrt_le_sqrt hsq
    calc
      (k : ℝ) * Real.sqrt (detComplexity f : ℝ)
        ≤ (k : ℝ) * (parityCertComplexity f : ℝ) :=
          mul_le_mul_of_nonneg_left hsqrt (Nat.cast_nonneg k)
      _ ≤ (detComplexity (directSumFun k f) : ℝ) := hC_real
  · intro hsp2
    have htsang : (detComplexity f : ℝ) ≤
        (parityCertComplexity f : ℝ) * (Nat.log 2 (fourierSparsity f) : ℝ) := by
      exact_mod_cast detComplexity_le_parityCertComplexity_mul_log_spar f
    have hlog_le : (Nat.log 2 (fourierSparsity f) : ℝ) ≤ Real.logb 2 (fourierSparsity f : ℝ) := by
      have hpow : (2 : ℝ) ^ Nat.log 2 (fourierSparsity f) ≤ (fourierSparsity f : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : fourierSparsity f ≠ 0)
      have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
    have hlog_pos : 0 < Real.logb 2 (fourierSparsity f : ℝ) := by
      have h1 : (1 : ℝ) < (fourierSparsity f : ℝ) := by
        exact_mod_cast (by omega : 1 < fourierSparsity f)
      exact Real.logb_pos (by norm_num) h1
    have hdiv : (detComplexity f : ℝ) / Real.logb 2 (fourierSparsity f : ℝ) ≤
        (parityCertComplexity f : ℝ) := by
      rw [div_le_iff₀ hlog_pos]
      exact htsang.trans (mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _))
    calc
      (k : ℝ) * ((detComplexity f : ℝ) / Real.logb 2 (fourierSparsity f : ℝ))
        ≤ (k : ℝ) * (parityCertComplexity f : ℝ) :=
          mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg k)
      _ ≤ (detComplexity (directSumFun k f) : ℝ) := hC_real

end DeterministicDirectSum

end Papers.arxiv_2412_06552
