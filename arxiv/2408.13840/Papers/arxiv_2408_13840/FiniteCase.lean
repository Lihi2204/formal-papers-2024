module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Bodirsky, Marcin Kozik, Florent
   Madelaine, Barnaby Martin, Michal Wrona, "Model-checking positive equality free logic on a
   fixed structure (direttissima)", arXiv:2408.13840, https://arxiv.org/abs/2408.13840. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_13840.Defs
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.Space
import Papers.arxiv_2408_13840.Duality
import Papers.arxiv_2408_13840.Hardness
import Papers.arxiv_2408_13840.Prenex
import Papers.arxiv_2408_13840.PSpaceFinite
import Papers.arxiv_2408_13840.LogSpace
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# The Finite Case (`sec:fin-class`)

Formalizes Section 4 (`main.tex:296-328`) of `arXiv:2408.13840`:

* **Lemma `lem:NP-finite`** (`mem_NP_MC_of_finite_not_breaksOr`): if `B` is finite and no sentence
  breaks `∨` on `B`, then `MC(B) ∈ NP`.
* **Lemma `lem:coNP-finite`** (`mem_coNP_MC_of_finite_not_breaksAnd`): if `B` is finite and no
  sentence breaks `∧` on `B`, then `MC(B) ∈ coNP`.
* **Finite Tetrachotomy Corollary** (`finite_tetrachotomy`): for every finite nonempty structure
  `B`, `MC(B)` is in `L`, `NP`-complete, `coNP`-complete, or `PSPACE`-complete according to which
  of `∧` and `∨` break on `B`.

## Main results

* `Papers.arxiv_2408_13840.mem_NP_MC_of_finite_not_breaksOr`
* `Papers.arxiv_2408_13840.mem_coNP_MC_of_finite_not_breaksAnd`
* `Papers.arxiv_2408_13840.finite_tetrachotomy`
-/

public section

namespace Papers.arxiv_2408_13840

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Complexity Turing.MultiTapeTM

section FiniteNP

variable {L : Language.{0, 0}}

/-! ### Finite disjunctions and quantifier-prefix manipulation -/

/-- Nonempty finite disjunction `φ ∨ ψ₁ ∨ ... ∨ ψₖ`. -/
private def bigOr (φ : PEFFormula L) : List (PEFFormula L) → PEFFormula L
  | [] => φ
  | ψ :: rest => φ.or (bigOr ψ rest)

private theorem mem_freeVars_bigOr {x : ℕ} :
    ∀ (φ : PEFFormula L) (rest : List (PEFFormula L)),
      x ∈ (bigOr φ rest).freeVars ↔ x ∈ φ.freeVars ∨ ∃ ψ ∈ rest, x ∈ ψ.freeVars
  | φ, [] => by simp [bigOr]
  | φ, ψ :: rest => by
    simp only [bigOr, PEFFormula.freeVars, Finset.mem_union, mem_freeVars_bigOr ψ rest,
      List.mem_cons, exists_eq_or_imp]

private theorem realize_bigOr {B : Type*} [L.Structure B] (ρ : ℕ → B) :
    ∀ (φ : PEFFormula L) (rest : List (PEFFormula L)),
      (bigOr φ rest).Realize B ρ ↔ φ.Realize B ρ ∨ ∃ ψ ∈ rest, ψ.Realize B ρ
  | φ, [] => by simp [bigOr]
  | φ, ψ :: rest => by
    simp only [bigOr, PEFFormula.Realize, realize_bigOr ρ ψ rest, List.mem_cons, exists_eq_or_imp]

private theorem freeVars_applyPrefix_eq :
    ∀ (qs : List (QKind × ℕ)) (φ : PEFFormula L) (x : ℕ),
      x ∈ (applyPrefix qs φ).freeVars ↔ x ∈ φ.freeVars ∧ ∀ q ∈ qs, q.2 ≠ x
  | [], φ, x => by simp
  | (qk, y) :: qs, φ, x => by
    cases qk <;>
    · simp only [applyPrefix, PEFFormula.freeVars, Finset.mem_erase, freeVars_applyPrefix_eq qs φ x,
        List.mem_cons, forall_eq_or_imp]
      exact ⟨fun ⟨hxy, hf, hr⟩ => ⟨hf, fun hy => hxy hy.symm, hr⟩,
        fun ⟨hf, hy, hr⟩ => ⟨fun hxy => hy hxy.symm, hf, hr⟩⟩

private theorem closed_applyPrefix_iff_ex (qs : List (QKind × ℕ)) (φ : PEFFormula L) :
    (applyPrefix qs φ).Closed ↔ ∀ x ∈ φ.freeVars, ∃ q ∈ qs, q.2 = x := by
  rw [PEFFormula.closed_iff, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h x hx
    have := h x
    rw [freeVars_applyPrefix_eq] at this
    push Not at this
    exact this hx
  · intro h x hx
    rw [freeVars_applyPrefix_eq] at hx
    obtain ⟨q, hq, hqx⟩ := h x hx.1
    exact hx.2 q hq hqx

private theorem models_applyPrefix_bigOr_iff {B : Type*} [L.Structure B]
    (hOr : ¬ BreaksOr L B) (qs : List (QKind × ℕ)) :
    ∀ (φ : PEFFormula L) (rest : List (PEFFormula L)),
      (applyPrefix qs (bigOr φ rest)).Closed →
      ((applyPrefix qs (bigOr φ rest)).Models B ↔
        (applyPrefix qs φ).Models B ∨ ∃ ψ ∈ rest, (applyPrefix qs ψ).Models B)
  | φ, [], _ => by simp [bigOr]
  | φ, ψ :: rest, hcl => by
    have hcl' : (applyPrefix qs (bigOr ψ rest)).Closed := by
      rw [closed_applyPrefix_iff_ex] at hcl ⊢
      intro x hx
      exact hcl x (by simp [bigOr, hx])
    rw [bigOr, models_applyPrefix_or_iff hOr hcl,
      models_applyPrefix_bigOr_iff hOr qs ψ rest hcl']
    simp

private theorem realize_applyPrefix_congr {B : Type*} [L.Structure B] :
    ∀ (qs : List (QKind × ℕ)) {φ ψ : PEFFormula L},
      (∀ ρ : ℕ → B, φ.Realize B ρ ↔ ψ.Realize B ρ) →
      ∀ ρ : ℕ → B, (applyPrefix qs φ).Realize B ρ ↔ (applyPrefix qs ψ).Realize B ρ
  | [], _, _, h, ρ => h ρ
  | (.all, x) :: qs, _, _, h, ρ =>
    forall_congr' fun a => realize_applyPrefix_congr qs h (Function.update ρ x a)
  | (.ex, x) :: qs, _, _, h, ρ =>
    exists_congr fun a => realize_applyPrefix_congr qs h (Function.update ρ x a)

private theorem realize_applyPrefix_mono' {B : Type*} [L.Structure B] :
    ∀ (qs : List (QKind × ℕ)) {φ ψ : PEFFormula L},
      (∀ ρ : ℕ → B, φ.Realize B ρ → ψ.Realize B ρ) →
      ∀ ρ : ℕ → B, (applyPrefix qs φ).Realize B ρ → (applyPrefix qs ψ).Realize B ρ
  | [], _, _, h, ρ, hφ => h ρ hφ
  | (.all, x) :: qs, _, _, h, ρ, hφ =>
    fun a => realize_applyPrefix_mono' qs h (Function.update ρ x a) (hφ a)
  | (.ex, x) :: qs, _, _, h, ρ, ⟨a, ha⟩ =>
    ⟨a, realize_applyPrefix_mono' qs h (Function.update ρ x a) ha⟩

private theorem realize_applyPrefix_ex_list {B : Type*} [L.Structure B] :
    ∀ (vs : List ℕ) (φ : PEFFormula L) (ρ : ℕ → B),
      vs.Nodup →
      ((applyPrefix (vs.map (.ex, ·)) φ).Realize B ρ ↔
        ∃ f : ℕ → B, (∀ z, z ∉ vs → f z = ρ z) ∧ φ.Realize B f)
  | [], φ, ρ, _ => by
    simp only [List.map_nil, applyPrefix, List.not_mem_nil, not_false_eq_true, forall_true_left]
    exact ⟨fun h => ⟨ρ, fun _ => rfl, h⟩, fun ⟨f, hf, h⟩ => by
      have : f = ρ := funext hf; rwa [← this]⟩
  | v :: vs, φ, ρ, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, applyPrefix_cons_ex, PEFFormula.realize_ex]
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨f, hf, hφ⟩ := (realize_applyPrefix_ex_list vs φ _ hnd.2).mp ha
      refine ⟨f, fun z hz => ?_, hφ⟩
      rw [List.mem_cons, not_or] at hz
      rw [hf z hz.2, Function.update_of_ne hz.1]
    · rintro ⟨f, hf, hφ⟩
      refine ⟨f v, (realize_applyPrefix_ex_list vs φ _ hnd.2).mpr ⟨f, fun z hz => ?_, hφ⟩⟩
      by_cases hzv : z = v
      · subst hzv; simp
      · rw [Function.update_of_ne hzv, hf z (by simp [hzv, hz])]

private theorem realize_applyPrefix_all_list {B : Type*} [L.Structure B] :
    ∀ (vs : List ℕ) (φ : PEFFormula L) (ρ : ℕ → B),
      vs.Nodup →
      ((applyPrefix (vs.map (.all, ·)) φ).Realize B ρ ↔
        ∀ f : ℕ → B, (∀ z, z ∉ vs → f z = ρ z) → φ.Realize B f)
  | [], φ, ρ, _ => by
    simp only [List.map_nil, applyPrefix, List.not_mem_nil, not_false_eq_true, forall_true_left]
    exact ⟨fun h f hf => by have : f = ρ := funext hf; rwa [this], fun h => h ρ fun _ => rfl⟩
  | v :: vs, φ, ρ, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, applyPrefix_cons_all, PEFFormula.realize_all]
    constructor
    · intro h f hf
      refine (realize_applyPrefix_all_list vs φ (Function.update ρ v (f v)) hnd.2).mp (h (f v)) f ?_
      intro z hz
      by_cases hzv : z = v
      · subst hzv; simp
      · rw [Function.update_of_ne hzv, hf z (by simp [hzv, hz])]
    · intro h a
      refine (realize_applyPrefix_all_list vs φ (Function.update ρ v a) hnd.2).mpr
        fun f hf => h f ?_
      intro z hz
      rw [List.mem_cons, not_or] at hz
      rw [hf z hz.2, Function.update_of_ne hz.1]

/-- Key quantifier swap on finite structures without `∨`-breaking (`main.tex:305-306`):
inside any closed prefix `qs₁`, an adjacent `∀ x ∃ y` (`x ≠ y`) is equivalent to `∃ y ∀ x`. -/
private theorem swap_all_ex_models {B : Type*} [Finite B] [Nonempty B] [L.Structure B]
    (hOr : ¬ BreaksOr L B) (qs₁ : List (QKind × ℕ)) {x y : ℕ} (hxy : x ≠ y)
    (θ : PEFFormula L) (hcl : (applyPrefix (qs₁ ++ [(.all, x), (.ex, y)]) θ).Closed) :
    (applyPrefix (qs₁ ++ [(.all, x), (.ex, y)]) θ).Models B ↔
      (applyPrefix (qs₁ ++ [(.ex, y), (.all, x)]) θ).Models B := by
  have : Fintype B := Fintype.ofFinite B
  constructor
  · intro hmod
    let m := Fintype.card B
    have hm : 0 < m := Fintype.card_pos
    obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    let e : B ≃ Fin m := Fintype.equivFin B
    let M : ℕ := 1 + x + y + (qs₁.map Prod.snd).foldl max 0 + θ.freeVars.sup id
    have hM_x : x < M := by omega
    have hM_y : y < M := by omega
    have hM_fv : ∀ z ∈ θ.freeVars, z < M := fun z hz => by
      have : z ≤ θ.freeVars.sup id := Finset.le_sup (f := id) hz
      omega
    let ys : List ℕ := (List.range m).map (M + ·)
    have hys_nd : ys.Nodup := by
      rw [List.nodup_map_iff (fun _ _ h => by omega)]
      exact List.nodup_range
    let φs : Fin m → PEFFormula L := fun i => θ.rename (Equiv.swap y (M + i.1))
    let disj : PEFFormula L :=
      bigOr (φs ⟨0, hm⟩) ((List.finRange m').map fun j => φs ⟨j.1 + 1, by omega⟩)
    have hreal_φs : ∀ (i : Fin m) (ρ : ℕ → B),
        (φs i).Realize B ρ ↔ θ.Realize B (Function.update ρ y (ρ (M + i.1))) := fun i ρ => by
      rw [PEFFormula.realize_rename_of_inj (Equiv.swap y (M + i.1)).injective]
      apply θ.realize_congr
      intro z hz
      by_cases hzy : z = y
      · subst hzy; simp [Equiv.swap_apply_left]
      · have hzi : z ≠ M + i.1 := by have := hM_fv z hz; omega
        simp [Equiv.swap_apply_of_ne_of_ne hzy hzi, Function.update_of_ne hzy]
    have hreal_disj : ∀ (ρ : ℕ → B),
        disj.Realize B ρ ↔ ∃ i : Fin m, θ.Realize B (Function.update ρ y (ρ (M + i.1))) := by
      intro ρ
      rw [realize_bigOr]
      constructor
      · rintro (h0 | ⟨ψ, hψ, hreal⟩)
        · exact ⟨⟨0, hm⟩, (hreal_φs ⟨0, hm⟩ ρ).mp h0⟩
        · rw [List.mem_map] at hψ
          obtain ⟨j, _, rfl⟩ := hψ
          exact ⟨⟨j.1 + 1, by omega⟩, (hreal_φs ⟨j.1 + 1, by omega⟩ ρ).mp hreal⟩
      · rintro ⟨⟨i, hi⟩, hreal⟩
        cases i with
        | zero => exact Or.inl ((hreal_φs ⟨0, hm⟩ ρ).mpr hreal)
        | succ j =>
          refine Or.inr ⟨φs ⟨j + 1, hi⟩, ?_, (hreal_φs ⟨j + 1, hi⟩ ρ).mpr hreal⟩
          exact List.mem_map.mpr ⟨⟨j, by omega⟩, List.mem_finRange _, rfl⟩
    have hstepA : ∀ ρ : ℕ → B,
        (applyPrefix [(.all, x), (.ex, y)] θ).Realize B ρ ↔
        (applyPrefix (ys.map (.ex, ·) ++ [(.all, x)]) disj).Realize B ρ := by
      intro ρ
      rw [applyPrefix_append, realize_applyPrefix_ex_list ys _ ρ hys_nd]
      simp only [applyPrefix_cons_all, applyPrefix_cons_ex, applyPrefix_nil,
        PEFFormula.realize_all, PEFFormula.realize_ex]
      constructor
      · intro h
        choose g hg using h
        let f : ℕ → B := fun z =>
          if hge : M ≤ z ∧ z < M + m then g (e.symm ⟨z - M, by omega⟩) else ρ z
        refine ⟨f, fun z hz => ?_, fun a => ?_⟩
        · have hnot : ¬ (M ≤ z ∧ z < M + m) := by
            rintro ⟨h1, h2⟩
            exact hz (List.mem_map.mpr ⟨z - M, List.mem_range.mpr (by omega), by omega⟩)
          simp [f, hnot]
        · rw [hreal_disj]
          refine ⟨e a, ?_⟩
          have hf_eq : Function.update (Function.update f x a) y
              ((Function.update f x a) (M + (e a).1)) =
              Function.update (Function.update f x a) y (g a) := by
            have hne : M + (e a).1 ≠ x := by omega
            rw [Function.update_of_ne hne]
            have hcond : M ≤ M + (e a).1 ∧ M + (e a).1 < M + m := ⟨by omega, by omega⟩
            have hsub : M + (e a).1 - M = (e a).1 := by omega
            have hfa : f (M + (e a).1) = g a := by
              simp [f, hcond, hsub]
            rw [hfa]
          rw [hf_eq]
          refine (θ.realize_congr fun z hz => ?_).mpr (hg a)
          by_cases hzy : z = y
          · subst hzy; simp
          · by_cases hzx : z = x
            · subst hzx; simp [hxy]
            · rw [Function.update_of_ne hzy, Function.update_of_ne hzx,
                Function.update_of_ne hzy, Function.update_of_ne hzx]
              have hlt := hM_fv z hz
              have hnot : ¬ (M ≤ z ∧ z < M + m) := by omega
              simp [f, hnot]
      · rintro ⟨f, hf, hdisj⟩ a
        obtain ⟨i, hi⟩ := (hreal_disj (Function.update f x a)).mp (hdisj a)
        refine ⟨(Function.update f x a) (M + i.1), ?_⟩
        refine (θ.realize_congr fun z hz => ?_).mp hi
        by_cases hzy : z = y
        · subst hzy; simp
        · by_cases hzx : z = x
          · subst hzx; simp [hxy]
          · rw [Function.update_of_ne hzy, Function.update_of_ne hzx,
              Function.update_of_ne hzy, Function.update_of_ne hzx]
            have hlt := hM_fv z hz
            apply hf z
            intro hmem
            rw [List.mem_map] at hmem
            obtain ⟨j, _, hj⟩ := hmem
            omega
    have hdisj_mod : (applyPrefix (qs₁ ++ ys.map (.ex, ·) ++ [(.all, x)]) disj).Models B := by
      intro ρ
      rw [List.append_assoc, applyPrefix_append]
      exact (realize_applyPrefix_congr qs₁ hstepA ρ).mp (by
        rw [← applyPrefix_append]; exact hmod ρ)
    have hcl_disj : (applyPrefix (qs₁ ++ ys.map (.ex, ·) ++ [(.all, x)]) disj).Closed := by
      rw [closed_applyPrefix_iff_ex] at hcl ⊢
      intro z hz
      have hfree_φs : ∀ (i : Fin m), z ∈ (φs i).freeVars →
          ∃ q ∈ qs₁ ++ ys.map (.ex, ·) ++ [(.all, x)], q.2 = z := by
        intro i hzi
        rw [PEFFormula.freeVars_rename_of_inj (Equiv.swap y (M + i.1)).injective,
          Finset.mem_image] at hzi
        obtain ⟨z', hz', hswap⟩ := hzi
        by_cases hzy : z' = y
        · subst hzy
          rw [Equiv.swap_apply_left] at hswap
          subst hswap
          refine ⟨(.ex, M + i.1), ?_, rfl⟩
          simp [ys]
        · have hzi' : z' ≠ M + i.1 := by have := hM_fv z' hz'; omega
          rw [Equiv.swap_apply_of_ne_of_ne hzy hzi'] at hswap
          subst hswap
          obtain ⟨q, hq, hqz⟩ := hcl z' hz'
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with hq1 | rfl | rfl
          · exact ⟨q, by simp [hq1], hqz⟩
          · exact ⟨(.all, x), by simp, hqz⟩
          · exact absurd hqz.symm hzy
      rw [mem_freeVars_bigOr] at hz
      rcases hz with h0 | ⟨ψ, hψ, hzψ⟩
      · exact hfree_φs ⟨0, hm⟩ h0
      · rw [List.mem_map] at hψ
        obtain ⟨j, _, rfl⟩ := hψ
        exact hfree_φs ⟨j.1 + 1, by omega⟩ hzψ
    have hsplit := (models_applyPrefix_bigOr_iff hOr _ _ _ hcl_disj).mp hdisj_mod
    have hex_i : ∃ i : Fin m,
        (applyPrefix (qs₁ ++ ys.map (.ex, ·) ++ [(.all, x)]) (φs i)).Models B := by
      rcases hsplit with h0 | ⟨ψ, hψ, hmodψ⟩
      · exact ⟨⟨0, hm⟩, h0⟩
      · rw [List.mem_map] at hψ
        obtain ⟨j, _, rfl⟩ := hψ
        exact ⟨⟨j.1 + 1, by omega⟩, hmodψ⟩
    obtain ⟨i, hi_mod⟩ := hex_i
    have hstepD : ∀ ρ : ℕ → B,
        (applyPrefix (ys.map (.ex, ·) ++ [(.all, x)]) (φs i)).Realize B ρ →
        (applyPrefix [(.ex, y), (.all, x)] θ).Realize B ρ := by
      intro ρ h
      rw [applyPrefix_append, realize_applyPrefix_ex_list ys _ ρ hys_nd] at h
      obtain ⟨f, hf, hfa⟩ := h
      simp only [applyPrefix_cons_all, applyPrefix_cons_ex, applyPrefix_nil,
        PEFFormula.realize_all, PEFFormula.realize_ex] at hfa ⊢
      refine ⟨f (M + i.1), fun a => ?_⟩
      have h1 := (hreal_φs i (Function.update f x a)).mp (hfa a)
      have hne : M + i.1 ≠ x := by omega
      rw [Function.update_of_ne hne] at h1
      refine (θ.realize_congr fun z hz => ?_).mp h1
      by_cases hzy : z = y
      · subst hzy; rw [Function.update_self, Function.update_of_ne hxy.symm, Function.update_self]
      · by_cases hzx : z = x
        · subst hzx; rw [Function.update_of_ne hzy, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hzy, Function.update_of_ne hzx,
            Function.update_of_ne hzx, Function.update_of_ne hzy]
          have hlt := hM_fv z hz
          apply hf z
          intro hmem; rw [List.mem_map] at hmem; obtain ⟨j, _, hj⟩ := hmem; omega
    intro ρ
    rw [applyPrefix_append]
    exact realize_applyPrefix_mono' qs₁ hstepD ρ (by
      rw [← applyPrefix_append, ← List.append_assoc]; exact hi_mod ρ)
  · intro hmod ρ
    rw [applyPrefix_append]
    refine realize_applyPrefix_mono' qs₁ (fun ρ' h => ?_) ρ (by
      rw [← applyPrefix_append]; exact hmod ρ)
    simp only [applyPrefix_cons_all, applyPrefix_cons_ex, applyPrefix_nil,
      PEFFormula.realize_all, PEFFormula.realize_ex] at h ⊢
    obtain ⟨b, hb⟩ := h
    intro a
    refine ⟨b, ?_⟩
    have hupd : Function.update (Function.update ρ' x a) y b =
        Function.update (Function.update ρ' y b) x a := Function.update_comm hxy _ _ _
    rw [hupd]
    exact hb a

private theorem bubble_all_past_ex {B : Type*} [Finite B] [Nonempty B] [L.Structure B]
    (hOr : ¬ BreaksOr L B) (x : ℕ) (tail : List (QKind × ℕ)) (φ : PEFFormula L) :
    ∀ (exs pre : List (QKind × ℕ)),
      (∀ q ∈ exs, q.1 = .ex ∧ q.2 ≠ x) →
      (applyPrefix (pre ++ (.all, x) :: exs ++ tail) φ).Closed →
      ((applyPrefix (pre ++ (.all, x) :: exs ++ tail) φ).Models B ↔
        (applyPrefix (pre ++ exs ++ (.all, x) :: tail) φ).Models B)
  | [], pre, _, _ => by simp
  | (qk, y) :: exs, pre, hex, hcl => by
    obtain ⟨hqk, hne⟩ := hex (qk, y) List.mem_cons_self
    subst hqk
    have h1 : pre ++ (.all, x) :: (.ex, y) :: exs ++ tail =
        (pre ++ [(.all, x), (.ex, y)]) ++ (exs ++ tail) := by simp [List.append_assoc]
    have h2 : pre ++ (.ex, y) :: (.all, x) :: exs ++ tail =
        (pre ++ [(.ex, y), (.all, x)]) ++ (exs ++ tail) := by simp [List.append_assoc]
    have hcl1 : (applyPrefix (pre ++ [(.all, x), (.ex,
      y)]) (applyPrefix (exs ++ tail) φ)).Closed := by
      rwa [← applyPrefix_append, ← h1]
    have hswap := swap_all_ex_models hOr pre hne.symm (applyPrefix (exs ++ tail) φ) hcl1
    rw [← applyPrefix_append, ← h1, ← applyPrefix_append, ← h2] at hswap
    have hcl2 : (applyPrefix ((pre ++ [(.ex, y)]) ++ (.all, x) :: exs ++ tail) φ).Closed := by
      rw [closed_applyPrefix_iff_ex] at hcl ⊢
      intro z hz
      obtain ⟨q, hq, hqz⟩ := hcl z hz
      simp only [List.mem_append, List.mem_cons] at hq ⊢
      rcases hq with (hq | rfl | rfl | hq) | hq
      · exact ⟨q, Or.inl (Or.inl (Or.inl hq)), hqz⟩
      · exact ⟨(.all, x), Or.inl (Or.inr (Or.inl rfl)), hqz⟩
      · exact ⟨(.ex, y), Or.inl (Or.inl (Or.inr (Or.inl rfl))), hqz⟩
      · exact ⟨q, Or.inl (Or.inr (Or.inr hq)), hqz⟩
      · exact ⟨q, Or.inr hq, hqz⟩
    have ih := bubble_all_past_ex hOr x tail φ exs (pre ++ [(.ex, y)])
      (fun q hq => hex q (List.mem_cons_of_mem _ hq)) hcl2
    have h3 : (pre ++ [(.ex, y)]) ++ (.all, x) :: exs ++ tail =
        pre ++ (.ex, y) :: (.all, x) :: exs ++ tail := by simp [List.append_assoc]
    have h4 : (pre ++ [(.ex, y)]) ++ exs ++ (.all, x) :: tail =
        pre ++ ((.ex, y) :: exs) ++ (.all, x) :: tail := by simp [List.append_assoc]
    rw [h3, h4] at ih
    exact hswap.trans ih

private theorem reorder_prefix_models {B : Type*} [Finite B] [Nonempty B] [L.Structure B]
    (hOr : ¬ BreaksOr L B) (φ : PEFFormula L) :
    ∀ (qs pre : List (QKind × ℕ)),
      ((pre ++ qs).map Prod.snd).Nodup →
      (applyPrefix (pre ++ qs) φ).Closed →
      ((applyPrefix (pre ++ qs) φ).Models B ↔
        (applyPrefix (pre ++ qs.filter (fun p => decide (p.1 = .ex)) ++
          qs.filter (fun p => decide (p.1 = .all))) φ).Models B)
  | [], pre, _, _ => by simp
  | (.ex, y) :: rest, pre, hnd, hcl => by
    have hnd' : ((pre ++ [(QKind.ex, y)] ++ rest).map Prod.snd).Nodup := by
      simpa [List.append_assoc] using hnd
    have hcl' : (applyPrefix (pre ++ [(QKind.ex, y)] ++ rest) φ).Closed := by
      simpa [List.append_assoc] using hcl
    have ih := reorder_prefix_models hOr φ rest (pre ++ [(QKind.ex, y)]) hnd' hcl'
    simpa [List.filter_cons, List.append_assoc] using ih
  | (.all, x) :: rest, pre, hnd, hcl => by
    have hnd' : ((pre ++ [(QKind.all, x)] ++ rest).map Prod.snd).Nodup := by
      simpa [List.append_assoc] using hnd
    have hcl' : (applyPrefix (pre ++ [(QKind.all, x)] ++ rest) φ).Closed := by
      simpa [List.append_assoc] using hcl
    have ih := reorder_prefix_models hOr φ rest (pre ++ [(QKind.all, x)]) hnd' hcl'
    have hcl_mid : (applyPrefix (pre ++ (.all, x) ::
        rest.filter (fun p => decide (p.1 = .ex)) ++
        rest.filter (fun p => decide (p.1 = .all))) φ).Closed := by
      rw [closed_applyPrefix_iff_ex] at hcl ⊢
      intro z hz
      obtain ⟨q, hq, hqz⟩ := hcl z hz
      simp only [List.mem_append, List.mem_cons] at hq ⊢
      rcases hq with hq | rfl | hq
      · exact ⟨q, Or.inl (Or.inl hq), hqz⟩
      · exact ⟨(.all, x), Or.inl (Or.inr (Or.inl rfl)), hqz⟩
      · cases hq1 : q.1
        · exact ⟨q, Or.inr (List.mem_filter.mpr ⟨hq, by simp [hq1]⟩), hqz⟩
        · exact ⟨q, Or.inl (Or.inr (Or.inr (List.mem_filter.mpr ⟨hq, by simp [hq1]⟩))), hqz⟩
    have hex : ∀ q ∈ rest.filter (fun p => decide (p.1 = .ex)), q.1 = .ex ∧ q.2 ≠ x := by
      intro q hq
      rw [List.mem_filter, decide_eq_true_eq] at hq
      refine ⟨hq.2, ?_⟩
      rw [List.map_append, List.map_cons, List.nodup_append] at hnd
      have hnd_cons := List.nodup_cons.mp hnd.2.1
      intro hqx
      exact hnd_cons.1 (List.mem_map.mpr ⟨q, hq.1, hqx⟩)
    have hbub := bubble_all_past_ex hOr x (rest.filter (fun p => decide (p.1 = .all))) φ
      (rest.filter (fun p => decide (p.1 = .ex))) pre hex hcl_mid
    have heq1 : pre ++ [(.all, x)] ++ rest = pre ++ (.all, x) :: rest := by simp
    have heq2 : pre ++ [(.all, x)] ++ rest.filter (fun p => decide (p.1 = .ex)) ++
        rest.filter (fun p => decide (p.1 = .all)) =
        pre ++ (.all, x) :: rest.filter (fun p => decide (p.1 = .ex)) ++
        rest.filter (fun p => decide (p.1 = .all)) := by simp [List.append_assoc]
    rw [heq1, heq2] at ih
    simpa [List.filter_cons, List.append_assoc] using ih.trans hbub

/-! ### DNF pushdown of universal quantifiers to atoms -/

private def IsConj : PEFFormula L → Prop
  | .rel _ _ => True
  | .and φ ψ => IsConj φ ∧ IsConj ψ
  | .or _ _ | .all _ _ | .ex _ _ => False

private def dnfList : PEFFormula L → List (PEFFormula L)
  | .rel r args => [.rel r args]
  | .and φ ψ => (dnfList φ).flatMap fun a => (dnfList ψ).map fun b => a.and b
  | .or φ ψ => dnfList φ ++ dnfList ψ
  | .all _ _ | .ex _ _ => []

private theorem dnfList_nonempty : ∀ {φ : PEFFormula L}, φ.IsQF → dnfList φ ≠ []
  | .rel _ _, _ => by simp [dnfList]
  | .and φ ψ, ⟨h₁, h₂⟩ => by
    have hne₁ := dnfList_nonempty h₁
    have hne₂ := dnfList_nonempty h₂
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne₁
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ hne₂
    exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩)
  | .or φ _, ⟨h₁, _⟩ => by
    have hne₁ := dnfList_nonempty h₁
    intro h
    rw [dnfList, List.append_eq_nil_iff] at h
    exact hne₁ h.1
  | .all _ _, h => False.elim h
  | .ex _ _, h => False.elim h

private theorem isConj_of_mem_dnfList :
    ∀ {φ : PEFFormula L}, φ.IsQF → ∀ α ∈ dnfList φ, IsConj α
  | .rel _ _, _, α, h => by simp only [dnfList, List.mem_singleton] at h; subst h; trivial
  | .and φ ψ, ⟨h₁, h₂⟩, α, h => by
    rw [dnfList, List.mem_flatMap] at h
    obtain ⟨a, ha, hb⟩ := h
    rw [List.mem_map] at hb
    obtain ⟨b, hb, rfl⟩ := hb
    exact ⟨isConj_of_mem_dnfList h₁ a ha, isConj_of_mem_dnfList h₂ b hb⟩
  | .or φ ψ, ⟨h₁, h₂⟩, α, h => by
    rw [dnfList, List.mem_append] at h
    rcases h with h | h
    · exact isConj_of_mem_dnfList h₁ α h
    · exact isConj_of_mem_dnfList h₂ α h
  | .all _ _, h, _, _ => False.elim h
  | .ex _ _, h, _, _ => False.elim h

private theorem freeVars_subset_of_mem_dnfList :
    ∀ {φ : PEFFormula L}, φ.IsQF → ∀ α ∈ dnfList φ, α.freeVars ⊆ φ.freeVars
  | .rel _ _, _, α, h => by
    simp only [dnfList, List.mem_singleton] at h; subst h; exact Finset.Subset.rfl
  | .and φ ψ, ⟨h₁, h₂⟩, α, h => by
    rw [dnfList, List.mem_flatMap] at h
    obtain ⟨a, ha, hb⟩ := h
    rw [List.mem_map] at hb
    obtain ⟨b, hb, rfl⟩ := hb
    exact Finset.union_subset_union
      (freeVars_subset_of_mem_dnfList h₁ a ha) (freeVars_subset_of_mem_dnfList h₂ b hb)
  | .or φ ψ, ⟨h₁, h₂⟩, α, h => by
    rw [dnfList, List.mem_append] at h
    rcases h with h | h
    · exact (freeVars_subset_of_mem_dnfList h₁ α h).trans Finset.subset_union_left
    · exact (freeVars_subset_of_mem_dnfList h₂ α h).trans Finset.subset_union_right
  | .all _ _, h, _, _ => False.elim h
  | .ex _ _, h, _, _ => False.elim h

private theorem realize_iff_exists_dnfList {B : Type*} [L.Structure B] (ρ : ℕ → B) :
    ∀ {φ : PEFFormula L}, φ.IsQF →
      (φ.Realize B ρ ↔ ∃ α ∈ dnfList φ, α.Realize B ρ)
  | .rel _ _, _ => by simp [dnfList]
  | .and φ ψ, ⟨h₁, h₂⟩ => by
    rw [PEFFormula.Realize, realize_iff_exists_dnfList ρ h₁, realize_iff_exists_dnfList ρ h₂]
    constructor
    · rintro ⟨⟨a, ha, hfa⟩, ⟨b, hb, hfb⟩⟩
      exact ⟨a.and b, List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩, hfa, hfb⟩
    · rintro ⟨α, hα, hreal⟩
      rw [dnfList, List.mem_flatMap] at hα
      obtain ⟨a, ha, hb⟩ := hα
      rw [List.mem_map] at hb
      obtain ⟨b, hb, rfl⟩ := hb
      exact ⟨⟨a, ha, hreal.1⟩, ⟨b, hb, hreal.2⟩⟩
  | .or φ ψ, ⟨h₁, h₂⟩ => by
    rw [PEFFormula.realize_or, realize_iff_exists_dnfList ρ h₁, realize_iff_exists_dnfList ρ h₂]
    simp only [dnfList, List.mem_append]
    constructor
    · rintro (⟨α, hα, hr⟩ | ⟨α, hα, hr⟩)
      · exact ⟨α, Or.inl hα, hr⟩
      · exact ⟨α, Or.inr hα, hr⟩
    · rintro ⟨α, hα | hα, hr⟩
      · exact Or.inl ⟨α, hα, hr⟩
      · exact Or.inr ⟨α, hα, hr⟩
  | .all _ _, h => False.elim h
  | .ex _ _, h => False.elim h

private theorem evalQF_iff_exists_dnfList (v : Vocabulary L) (evalAtom : ℕ → List ℕ → Bool) :
    ∀ {φ : PEFFormula L}, φ.IsQF →
      (φ.evalQF v evalAtom = true ↔ ∃ α ∈ dnfList φ, α.evalQF v evalAtom = true)
  | .rel _ _, _ => by simp [dnfList]
  | .and φ ψ, ⟨h₁, h₂⟩ => by
    simp only [PEFFormula.evalQF, Bool.and_eq_true,
      evalQF_iff_exists_dnfList v evalAtom h₁, evalQF_iff_exists_dnfList v evalAtom h₂]
    constructor
    · rintro ⟨⟨a, ha, hfa⟩, ⟨b, hb, hfb⟩⟩
      exact ⟨a.and b, List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩,
        by simp [hfa, hfb]⟩
    · rintro ⟨α, hα, hreal⟩
      rw [dnfList, List.mem_flatMap] at hα
      obtain ⟨a, ha, hb⟩ := hα
      rw [List.mem_map] at hb
      obtain ⟨b, hb, rfl⟩ := hb
      simp only [PEFFormula.evalQF_and, Bool.and_eq_true] at hreal
      exact ⟨⟨a, ha, hreal.1⟩, ⟨b, hb, hreal.2⟩⟩
  | .or φ ψ, ⟨h₁, h₂⟩ => by
    simp only [PEFFormula.evalQF_or, Bool.or_eq_true,
      evalQF_iff_exists_dnfList v evalAtom h₁, evalQF_iff_exists_dnfList v evalAtom h₂]
    simp only [dnfList, List.mem_append]
    constructor
    · rintro (⟨α, hα, hr⟩ | ⟨α, hα, hr⟩)
      · exact ⟨α, Or.inl hα, hr⟩
      · exact ⟨α, Or.inr hα, hr⟩
    · rintro ⟨α, hα | hα, hr⟩
      · exact Or.inl ⟨α, hα, hr⟩
      · exact Or.inr ⟨α, hα, hr⟩
  | .all _ _, h => False.elim h
  | .ex _ _, h => False.elim h

private theorem realize_all_isConj_iff {B : Type*} [L.Structure B] (v : Vocabulary L)
    (alls : List ℕ) (hnd : alls.Nodup) (evalAtom : ℕ → List ℕ → Bool) (ρ : ℕ → B) (q : ℕ)
    (hatom : ∀ {n} (r : L.Relations n) (args : Fin n → ℕ),
      (∀ i, args i < q) →
      (evalAtom (v.index ⟨n, r⟩) (List.ofFn args) = true ↔
        ∀ σ : ℕ → B, (∀ z, z ∉ alls → σ z = ρ z) → Structure.RelMap r (fun i => σ (args i)))) :
    ∀ {α : PEFFormula L}, IsConj α → (∀ z ∈ α.freeVars, z < q) →
      ((applyPrefix (alls.map (.all, ·)) α).Realize B ρ ↔ α.evalQF v evalAtom = true)
  | .rel r args, _, hbv => by
    rw [realize_applyPrefix_all_list alls _ ρ hnd]
    exact (hatom r args fun i => hbv (args i) (by simp)).symm
  | .and α β, ⟨h₁, h₂⟩, hbv => by
    rw [realize_applyPrefix_all_list alls _ ρ hnd]
    simp only [PEFFormula.Realize, forall_and, PEFFormula.evalQF, Bool.and_eq_true]
    rw [← realize_applyPrefix_all_list alls α ρ hnd, ← realize_applyPrefix_all_list alls β ρ hnd]
    exact and_congr
      (realize_all_isConj_iff v alls hnd evalAtom ρ q hatom h₁
        fun z hz => hbv z (by simp [hz]))
      (realize_all_isConj_iff v alls hnd evalAtom ρ q hatom h₂
        fun z hz => hbv z (by simp [hz]))
  | .or _ _, h, _ | .all _ _, h, _ | .ex _ _, h, _ => False.elim h

/-! ### Polynomial-time NP atom verifier for finite structures -/

/-- Match a witness natural number `x` against a `Fin m` target (out-of-range clamps to `0`). -/
private def matchesFin (m : ℕ) (x : ℕ) (c : Fin m) : Bool :=
  if c.1 = 0 then decide (x = 0) || !decide (x < m) else decide (x = c.1)

private def clampFin {m : ℕ} (hm : 0 < m) (x : ℕ) : Fin m :=
  if h : x < m then ⟨x, h⟩ else ⟨0, hm⟩

private theorem matchesFin_eq_true_iff {m : ℕ} (hm : 0 < m) (x : ℕ) (c : Fin m) :
    matchesFin m x c = true ↔ clampFin hm x = c := by
  unfold matchesFin clampFin
  by_cases hc0 : c.1 = 0
  · have hcEq : c = ⟨0, hm⟩ := Fin.ext hc0
    subst hcEq
    simp only [↓reduceIte, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt]
    split_ifs with hlt
    · simp only [Fin.mk.injEq]
      exact ⟨fun h => h.resolve_right (by omega), fun h => Or.inl h⟩
    · simp only [Nat.le_of_not_lt hlt, or_true]
  · simp only [hc0, ↓reduceIte, decide_eq_true_eq]
    split_ifs with hlt
    · exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
    · constructor
      · intro hx; exact absurd (hx ▸ c.2) hlt
      · intro h; exact absurd (congrArg Fin.val h).symm hc0

/-- Check whether tuple `t : Fin a → Fin m` is compatible with existential assignment `w` and
universal-variable equalities for atom arguments `args` under quantifier-kind list `kinds`. -/
private def tupleCompatible {a m : ℕ} (kinds : List Bool) (w : List ℕ) (args : List ℕ)
    (t : Fin a → Fin m) : Bool :=
  (List.finRange a).all (fun i =>
    let z := args.getD i.1 0
    if kinds.getD z false then matchesFin m (w.getD z 0) (t i) else true) &&
  (List.finRange a).all (fun i =>
    (List.finRange a).all (fun j =>
      let zi := args.getD i.1 0
      let zj := args.getD j.1 0
      if !kinds.getD zi false && !kinds.getD zj false && decide (zi = zj) then
        decide (t i = t j)
      else true))

/-- Fixed-arity universal-atom evaluator over finite structure `B` with `e : B ≃ Fin m`. -/
private noncomputable def evalAtomAtIdx (v : Vocabulary L) {B : Type*} [Fintype B] [L.Structure B]
    (e : B ≃ Fin (Fintype.card B)) (idx : Fin v.count)
    (kinds : List Bool) (w : List ℕ) (args : List ℕ) : Bool :=
  (Finset.univ : Finset (Fin (v.symbol idx).1 → Fin (Fintype.card B))).toList.all fun t =>
    if @decide (Structure.RelMap (v.symbol idx).2 (fun i => e.symm (t i)))
        (Classical.propDecidable _) then
      true
    else
      !tupleCompatible kinds w args t

/-- Atom oracle dispatched by relation index `relIdx`. -/
private noncomputable def evalAtomFinite (v : Vocabulary L) {B : Type*} [Fintype B] [L.Structure B]
    (e : B ≃ Fin (Fintype.card B)) (par : List Bool × List ℕ) (relIdx : ℕ) (args : List ℕ) :
    Bool :=
  (List.finRange v.count).foldr
    (fun idx acc => if decide (relIdx = idx.1) then evalAtomAtIdx v e idx par.1 par.2 args else acc)
    false

private theorem evalAtomFinite_eq_true_iff (v : Vocabulary L) {B : Type*} [Fintype B] [Nonempty B]
    [L.Structure B] (e : B ≃ Fin (Fintype.card B)) (kinds : List Bool) (w : List ℕ)
    {n : ℕ} (r : L.Relations n) (args : Fin n → ℕ) :
    evalAtomFinite v e (kinds, w) (v.index ⟨n, r⟩) (List.ofFn args) = true ↔
      ∀ σ : ℕ → B,
        (∀ z, kinds.getD z false = true →
          σ z = e.symm (clampFin Fintype.card_pos (w.getD z 0))) →
        Structure.RelMap r (fun i => σ (args i)) := by
  let hm : 0 < Fintype.card B := Fintype.card_pos
  have hfold : ∀ (l : List (Fin v.count)) (relIdx : ℕ),
      (l.foldr (fun idx acc =>
        if decide (relIdx = idx.1) then evalAtomAtIdx v e idx kinds w (List.ofFn args) else acc)
        false) =
      if h : ∃ idx ∈ l, relIdx = idx.1 then
        evalAtomAtIdx v e (Classical.choose h) kinds w (List.ofFn args)
      else false := by
    intro l relIdx
    induction l with
    | nil => simp
    | cons idx l ih =>
      simp only [List.foldr_cons]
      by_cases heq : relIdx = idx.1
      · simp only [heq, decide_true, ↓reduceIte]
        have hex : ∃ j ∈ idx :: l, idx.1 = j.1 := ⟨idx, List.mem_cons_self, rfl⟩
        simp only [hex, ↓reduceDIte]
        have hch : Classical.choose hex = idx := Fin.ext (Classical.choose_spec hex).2.symm
        rw [hch]
      · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte, ih]
        by_cases hex' : ∃ j ∈ l, relIdx = j.1
        · have hex : ∃ j ∈ idx :: l, relIdx = j.1 :=
            let ⟨j, hj, hje⟩ := hex'; ⟨j, List.mem_cons_of_mem _ hj, hje⟩
          simp only [hex', hex, ↓reduceDIte]
          have hch : Classical.choose hex' = Classical.choose hex :=
            Fin.ext ((Classical.choose_spec hex').2.symm.trans (Classical.choose_spec hex).2)
          rw [hch]
        · have hnot : ¬ ∃ j ∈ idx :: l, relIdx = j.1 := by
            rintro ⟨j, hj, hje⟩
            rw [List.mem_cons] at hj
            rcases hj with rfl | hj
            · exact heq hje
            · exact hex' ⟨j, hj, hje⟩
          simp only [hex', hnot, ↓reduceDIte]
  let idx0 : Fin v.count := ⟨v.index ⟨n, r⟩, v.index_lt ⟨n, r⟩⟩
  have hsym : v.symbol idx0 = ⟨n, r⟩ := by simp [idx0, Vocabulary.index]
  have hev : evalAtomFinite v e (kinds, w) (v.index ⟨n, r⟩) (List.ofFn args) =
      evalAtomAtIdx v e idx0 kinds w (List.ofFn args) := by
    unfold evalAtomFinite
    rw [hfold]
    have hex : ∃ j ∈ List.finRange v.count, v.index ⟨n, r⟩ = j.1 :=
      ⟨idx0, List.mem_finRange idx0, rfl⟩
    simp only [hex, ↓reduceDIte]
    have hch : Classical.choose hex = idx0 := Fin.ext (Classical.choose_spec hex).2.symm
    rw [hch]
  rw [hev]
  -- Transport along `hsym : v.symbol idx0 = ⟨n, r⟩`
  have hEq : ∀ (s : Σ k, L.Relations k) (h : s = ⟨n, r⟩),
      ((Finset.univ : Finset (Fin s.1 → Fin (Fintype.card B))).toList.all fun t =>
        if @decide (Structure.RelMap s.2 (fun i => e.symm (t i))) (Classical.propDecidable _) then
          true
        else !tupleCompatible kinds w (List.ofFn args) t) = true ↔
      ∀ σ : ℕ → B,
        (∀ z, kinds.getD z false = true → σ z = e.symm (clampFin hm (w.getD z 0))) →
        Structure.RelMap r (fun i => σ (args i)) := by
    rintro _ rfl
    simp only [List.all_eq_true, Finset.mem_toList, Finset.mem_univ, forall_const]
    have hget : ∀ i : Fin n, (List.ofFn args).getD i.1 0 = args i := fun i => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp [i.2]
    constructor
    · intro hall σ hσ
      let t : Fin n → Fin (Fintype.card B) := fun i => e (σ (args i))
      have ht := hall t
      have hcomp : tupleCompatible kinds w (List.ofFn args) t = true := by
        simp only [tupleCompatible, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
          forall_const, hget]
        refine ⟨fun i => ?_, fun i j => ?_⟩
        · split_ifs with hex
          · rw [matchesFin_eq_true_iff hm]
            have h1 := hσ (args i) hex
            dsimp only [t]; rw [h1, Equiv.apply_symm_apply]
          · rfl
        · split_ifs with hcond
          · simp only [decide_eq_true_eq] at hcond
            exact decide_eq_true (congrArg (fun z => e (σ z)) hcond.2)
          · rfl
      split_ifs at ht with hrel
      · have hrel' : Structure.RelMap r (fun i => e.symm (t i)) :=
          (@decide_eq_true_eq _ (Classical.propDecidable _)).mp hrel
        simpa [t] using hrel'
      · rw [hcomp] at ht; simp at ht
    · intro hσ t
      by_cases hrel : Structure.RelMap r (fun i => e.symm (t i))
      · have hd : @decide (Structure.RelMap r (fun i => e.symm (t i)))
            (Classical.propDecidable _) = true :=
          (@decide_eq_true_eq _ (Classical.propDecidable _)).mpr hrel
        simp [hd]
      · have hd : @decide (Structure.RelMap r (fun i => e.symm (t i)))
            (Classical.propDecidable _) = false :=
          (@decide_eq_false_iff_not _ (Classical.propDecidable _)).mpr hrel
        simp only [hd, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true']
        rw [Bool.eq_false_iff]
        intro hcomp
        simp only [tupleCompatible, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
          forall_const, hget] at hcomp
        classical
        let σ : ℕ → B := fun z =>
          if kinds.getD z false = true then
            e.symm (clampFin hm (w.getD z 0))
          else if h : ∃ i : Fin n, args i = z then
            e.symm (t (Classical.choose h))
          else e.symm ⟨0, hm⟩
        have hσ_ex : ∀ z, kinds.getD z false = true →
            σ z = e.symm (clampFin hm (w.getD z 0)) := fun z hz => by
          simp only [σ, hz, ↓reduceIte]
        have hσ_args : (fun i => σ (args i)) = (fun i => e.symm (t i)) := by
          funext i
          dsimp only [σ]
          by_cases hex : kinds.getD (args i) false = true
          · simp only [hex, ↓reduceIte]
            have hm' := hcomp.1 i
            simp only [hex, ↓reduceIte, matchesFin_eq_true_iff hm] at hm'
            rw [hm']
          · have hhex : kinds.getD (args i) false = false := Bool.eq_false_iff.mpr hex
            simp only [hhex, Bool.false_eq_true, ↓reduceIte]
            have hexI : ∃ j : Fin n, args j = args i := ⟨i, rfl⟩
            simp only [hexI, ↓reduceDIte]
            let j := Classical.choose hexI
            have hj : args j = args i := Classical.choose_spec hexI
            have hcmp := hcomp.2 j i
            simp only [hj, hhex, Bool.not_false, true_and, decide_true, ↓reduceIte,
              decide_eq_true_eq] at hcmp
            rw [hcmp]
        exact hrel (hσ_args ▸ hσ σ hσ_ex)
  exact hEq (v.symbol idx0) hsym

private theorem polyTime_congr {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f encA encB) (h : ∀ x, f x = g x) :
    ComputableInPolyTime g encA encB := by
  rwa [show g = f from funext fun x => (h x).symm]

private theorem computableInPolyTime_listGetDBin {α γ : Type} {encA : α ↪ List Bool}
    {encIn : γ ↪ List Bool} {l : γ → List α} {idx : γ → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hi : ComputableInPolyTime idx encIn encNat) (fallback : α) :
    ComputableInPolyTime (fun x => (l x).getD (idx x) fallback) encIn encA := by
  have hlen : ComputableInPolyTime (fun x => (l x).length) encIn encUnary :=
    (ComputableInPolyTime.length_list encA).comp hl
  have hmin : ComputableInPolyTime (fun x => min (l x).length (idx x)) encIn encUnary :=
    ComputableInPolyTime.binary_min_unary' hlen hi
  have hget := ComputableInPolyTime.listGetDWithInput hl hmin fallback
  refine polyTime_congr hget fun x => ?_
  by_cases hlt : idx x < (l x).length
  · rw [Nat.min_eq_right (le_of_lt hlt)]
  · rw [Nat.min_eq_left (Nat.le_of_not_lt hlt), List.getD_eq_default _ _ (Nat.le_of_not_lt hlt),
      List.getD_eq_default _ _ le_rfl]

private theorem computableInPolyTime_allConst {α γ : Type} {encIn : γ ↪ List Bool}
    (xs : List α) (f : α → γ → Bool)
    (hf : ∀ a ∈ xs, ComputableInPolyTime (f a) encIn encBool) :
    ComputableInPolyTime (fun x => xs.all fun a => f a x) encIn encBool := by
  induction xs with
  | nil =>
    exact polyTime_congr (ComputableInPolyTime.const true) fun _ => rfl
  | cons a xs ih =>
    have h1 := hf a List.mem_cons_self
    have h2 := ih fun b hb => hf b (List.mem_cons_of_mem _ hb)
    exact polyTime_congr (ComputableInPolyTime.bool_and' h1 h2) fun x => by
      simp [List.all_cons]

private theorem computableInPolyTime_evalAtomFinite (v : Vocabulary L) {B : Type*} [Fintype B]
    [L.Structure B] (e : B ≃ Fin (Fintype.card B)) :
    ComputableInPolyTime
      (fun q : (List Bool × List ℕ) × (ℕ × List ℕ) => evalAtomFinite v e q.1 q.2.1 q.2.2)
      (encPair (encPair (encList encBool) (encList encNat)) (encPair encNat (encList encNat)))
      encBool := by
  set encP := encPair (encList encBool) (encList encNat)
  set encA := encPair encNat (encList encNat)
  set encQ := encPair encP encA
  have hKinds : ComputableInPolyTime (fun q : (List Bool × List ℕ) × (ℕ × List ℕ) => q.1.1)
      encQ (encList encBool) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hW : ComputableInPolyTime (fun q : (List Bool × List ℕ) × (ℕ × List ℕ) => q.1.2)
      encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hRel : ComputableInPolyTime (fun q : (List Bool × List ℕ) × (ℕ × List ℕ) => q.2.1)
      encQ encNat :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hArgs : ComputableInPolyTime (fun q : (List Bool × List ℕ) × (ℕ × List ℕ) => q.2.2)
      encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hAtIdx : ∀ idx : Fin v.count,
      ComputableInPolyTime
        (fun q : (List Bool × List ℕ) × (ℕ × List ℕ) => evalAtomAtIdx v e idx q.1.1 q.1.2 q.2.2)
        encQ encBool := by
    intro idx
    unfold evalAtomAtIdx
    refine computableInPolyTime_allConst _ _ fun t _ => ?_
    by_cases hrel : @decide (Structure.RelMap (v.symbol idx).2 (fun i => e.symm (t i)))
        (Classical.propDecidable _) = true
    · exact polyTime_congr (ComputableInPolyTime.const true) fun _ => by simp [hrel]
    · have hrelf : @decide (Structure.RelMap (v.symbol idx).2 (fun i => e.symm (t i)))
          (Classical.propDecidable _) = false := Bool.eq_false_iff.mpr hrel
      have harg (i : Fin (v.symbol idx).1) :
          ComputableInPolyTime (fun q : (List Bool × List ℕ) × (ℕ × List ℕ) => q.2.2.getD i.1 0)
            encQ encNat :=
        ComputableInPolyTime.listGetDWithInput hArgs
          (ComputableInPolyTime.const (encOut := encUnary) i.1) 0
      have hisEx (i : Fin (v.symbol idx).1) :
          ComputableInPolyTime
            (fun q : (List Bool × List ℕ) × (ℕ × List ℕ) => q.1.1.getD (q.2.2.getD i.1 0) false)
            encQ encBool :=
        computableInPolyTime_listGetDBin hKinds (harg i) false
      have hval (i : Fin (v.symbol idx).1) :
          ComputableInPolyTime
            (fun q : (List Bool × List ℕ) × (ℕ × List ℕ) => q.1.2.getD (q.2.2.getD i.1 0) 0)
            encQ encNat :=
        computableInPolyTime_listGetDBin hW (harg i) 0
      have hpart1 : ComputableInPolyTime
          (fun q : (List Bool × List ℕ) × (ℕ × List ℕ) =>
            (List.finRange (v.symbol idx).1).all fun i =>
              let z := q.2.2.getD i.1 0
              if q.1.1.getD z false then matchesFin (Fintype.card B) (q.1.2.getD z 0) (t i)
              else true)
          encQ encBool := by
        refine computableInPolyTime_allConst _ _ fun i _ => ?_
        have hmatch : ComputableInPolyTime
            (fun q : (List Bool × List ℕ) × (ℕ × List ℕ) =>
              matchesFin (Fintype.card B) (q.1.2.getD (q.2.2.getD i.1 0) 0) (t i))
            encQ encBool := by
          unfold matchesFin
          split_ifs
          · exact ComputableInPolyTime.bool_or'
              (ComputableInPolyTime.decide_eq' (hval i) (ComputableInPolyTime.const 0))
              (ComputableInPolyTime.bool_not.comp
                (ComputableInPolyTime.binary_lt' (hval i)
                  (ComputableInPolyTime.const (Fintype.card B))))
          · exact ComputableInPolyTime.decide_eq' (hval i) (ComputableInPolyTime.const (t i).1)
        exact (hisEx i).ite hmatch (ComputableInPolyTime.const true)
      have hpart2 : ComputableInPolyTime
          (fun q : (List Bool × List ℕ) × (ℕ × List ℕ) =>
            (List.finRange (v.symbol idx).1).all fun i =>
              (List.finRange (v.symbol idx).1).all fun j =>
                let zi := q.2.2.getD i.1 0
                let zj := q.2.2.getD j.1 0
                if !q.1.1.getD zi false && !q.1.1.getD zj false && decide (zi = zj) then
                  decide (t i = t j)
                else true)
          encQ encBool := by
        refine computableInPolyTime_allConst _ _ fun i _ =>
          computableInPolyTime_allConst _ _ fun j _ => ?_
        have hcond := ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and'
            (ComputableInPolyTime.bool_not.comp (hisEx i))
            (ComputableInPolyTime.bool_not.comp (hisEx j)))
          (ComputableInPolyTime.decide_eq' (harg i) (harg j))
        exact hcond.ite (ComputableInPolyTime.const (decide (t i = t j)))
          (ComputableInPolyTime.const true)
      have hnot := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.bool_and' hpart1 hpart2)
      exact polyTime_congr hnot fun q => by simp [hrelf, tupleCompatible]
  have hfold : ∀ (l : List (Fin v.count)),
      ComputableInPolyTime
        (fun q : (List Bool × List ℕ) × (ℕ × List ℕ) =>
          l.foldr
            (fun idx acc =>
              if decide (q.2.1 = idx.1) then evalAtomAtIdx v e idx q.1.1 q.1.2 q.2.2 else acc)
            false)
        encQ encBool := by
    intro l
    induction l with
    | nil => exact ComputableInPolyTime.const false
    | cons idx l ih =>
      have hcond := ComputableInPolyTime.decide_eq' hRel (ComputableInPolyTime.const idx.1)
      exact polyTime_congr (hcond.ite (hAtIdx idx) ih) fun q => by simp [List.foldr_cons]
  exact hfold (List.finRange v.count)

/-! ### Main theorems of Section 4 (`main.tex:300-328`) -/

/-- **Lemma `lem:NP-finite`** (`main.tex:300-303`, without the unused `BreaksAnd` hypothesis):
if `B` is a finite nonempty structure over a finite relational vocabulary `v` and no positive
equality-free sentence breaks `∨` on `B`, then `MC(B) ∈ NP`. -/
theorem mem_NP_MC_of_finite_not_breaksOr
    {L : Language.{0, 0}} (v : Vocabulary L)
    {B : Type*} [Finite B] [Nonempty B] [L.Structure B]
    (hOr : ¬ BreaksOr L B) :
    MC L B ∈ NP (encPEFSentence v) := by
  have : Fintype B := Fintype.ofFinite B
  let m := Fintype.card B
  have hm : 0 < m := Fintype.card_pos
  let e : B ≃ Fin m := Fintype.equivFin B
  let check : PEFSentence L × List ℕ → Bool := fun p =>
    evalQFTokens (evalAtomFinite v e ((prenexKinds p.1).map qkindToBool, p.2))
      ((prenexMatrix p.1).tokens v)
  have hcheck : ComputableInPolyTime check
      (encPair (encPEFSentence v) (encList encNat)) encBool := by
    have hs := ComputableInPolyTime.fst (encPEFSentence v) (encList encNat)
    have hw := ComputableInPolyTime.snd (encPEFSentence v) (encList encNat)
    have hpren := (computableInPolyTime_prenex (v := v)).comp hs
    have hkinds := (ComputableInPolyTime.fst _ _).comp hpren
    have hmat := (ComputableInPolyTime.snd _ _).comp hpren
    exact computableInPolyTime_evalQFTokens (hkinds.prod hw) hmat
      (computableInPolyTime_evalAtomFinite v e)
  -- Helper characterizing `s.Models B ↔ ∃ w, check (s, w) = true`
  have hsem : ∀ s : PEFSentence L,
      s.Models B ↔
        ∃ assign : ℕ → B,
          (prenexMatrix s).evalQF v
            (evalAtomFinite v e ((prenexKinds s).map qkindToBool,
              (List.range (prenexKinds s).length).map fun i => (e (assign i)).1)) = true := by
    intro s
    rw [models_prenex_iff (B := B) s]
    let qs := prenexPrefix s
    have hnd : (qs.map Prod.snd).Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro i j hij
      have hi : i.1 < (prenexKinds s).length := by simpa [qs] using i.2
      have hj : j.1 < (prenexKinds s).length := by simpa [qs] using j.2
      simp only [qs, List.getElem_map, prenexPrefix_getElem] at hij
      exact Fin.ext hij
    have hreord := reorder_prefix_models hOr (prenexMatrix s) qs [] (by simpa using hnd)
      (by simpa using closed_prenex s)
    simp only [List.nil_append] at hreord
    rw [hreord]
    let exQ := qs.filter (fun p => decide (p.1 = .ex))
    let allQ := qs.filter (fun p => decide (p.1 = .all))
    let exs := exQ.map Prod.snd
    let alls := allQ.map Prod.snd
    have hexQ_eq : exQ = exs.map (.ex, ·) := by
      simp only [exs, List.map_map]
      symm
      conv_rhs => rw [← List.map_id exQ]
      apply List.map_congr_left
      intro p hp
      have hp' := (List.mem_filter.mp hp).2
      rw [decide_eq_true_eq] at hp'
      exact Prod.ext hp'.symm rfl
    have hallQ_eq : allQ = alls.map (.all, ·) := by
      simp only [alls, List.map_map]
      symm
      conv_rhs => rw [← List.map_id allQ]
      apply List.map_congr_left
      intro p hp
      have hp' := (List.mem_filter.mp hp).2
      rw [decide_eq_true_eq] at hp'
      exact Prod.ext hp'.symm rfl
    have hnd_ex : exs.Nodup := by
      have : exs.Sublist (qs.map Prod.snd) := (List.filter_sublist).map Prod.snd
      exact hnd.sublist this
    have hnd_all : alls.Nodup := by
      have : alls.Sublist (qs.map Prod.snd) := (List.filter_sublist).map Prod.snd
      exact hnd.sublist this
    have hmem_all : ∀ z : ℕ, z ∈ alls ↔
        z < (prenexKinds s).length ∧ ((prenexKinds s).map qkindToBool).getD z false = false := by
      intro z
      simp only [alls, allQ, qs, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.exists,
        mem_prenexPrefix_iff]
      constructor
      · rintro ⟨qk, y, ⟨⟨hy, hget⟩, hqk⟩, rfl⟩
        refine ⟨hy, ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hy,
          Option.map_some, Option.getD_some, hget, hqk]; rfl
      · rintro ⟨hz, hfalse⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hz,
          Option.map_some, Option.getD_some] at hfalse
        have hqk : (prenexKinds s)[z]'hz = .all := by
          cases h : (prenexKinds s)[z]'hz
          · rfl
          · rw [h] at hfalse; simp at hfalse
        exact ⟨.all, z, ⟨⟨hz, hqk⟩, rfl⟩, rfl⟩
    have hmem_ex : ∀ z : ℕ, z ∈ exs ↔
        z < (prenexKinds s).length ∧ ((prenexKinds s).map qkindToBool).getD z false = true := by
      intro z
      simp only [exs, exQ, qs, List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.exists,
        mem_prenexPrefix_iff]
      constructor
      · rintro ⟨qk, y, ⟨⟨hy, hget⟩, hqk⟩, rfl⟩
        refine ⟨hy, ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hy,
          Option.map_some, Option.getD_some, hget, hqk]; rfl
      · rintro ⟨hz, htrue⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hz,
          Option.map_some, Option.getD_some] at htrue
        have hqk : (prenexKinds s)[z]'hz = .ex := by
          cases h : (prenexKinds s)[z]'hz
          · rw [h] at htrue; simp at htrue
          · rfl
        exact ⟨.ex, z, ⟨⟨hz, hqk⟩, rfl⟩, rfl⟩
    have hdnf_ne := dnfList_nonempty (prenexMatrix_isQF s)
    cases hdnf : dnfList (prenexMatrix s) with
    | nil => exact absurd hdnf hdnf_ne
    | cons α₀ rest =>
      have hreal_eq : ∀ ρ : ℕ → B,
          (prenexMatrix s).Realize B ρ ↔ (bigOr α₀ rest).Realize B ρ := fun ρ => by
        rw [realize_iff_exists_dnfList ρ (prenexMatrix_isQF s), hdnf, realize_bigOr]
        simp
      have hmod_bigOr :
          (applyPrefix (exQ ++ allQ) (prenexMatrix s)).Models B ↔
          (applyPrefix (exQ ++ allQ) (bigOr α₀ rest)).Models B :=
        forall_congr' fun ρ => realize_applyPrefix_congr (exQ ++ allQ) hreal_eq ρ
      rw [hmod_bigOr]
      have hcl_bigOr : (applyPrefix (exQ ++ allQ) (bigOr α₀ rest)).Closed := by
        rw [closed_applyPrefix_iff_ex]
        intro z hz
        have hz_mat : z ∈ (prenexMatrix s).freeVars := by
          rw [mem_freeVars_bigOr] at hz
          rcases hz with h0 | ⟨α, hα, hzα⟩
          · exact freeVars_subset_of_mem_dnfList (prenexMatrix_isQF s) α₀ (by simp [hdnf]) h0
          · exact freeVars_subset_of_mem_dnfList (prenexMatrix_isQF s) α (by simp [hdnf, hα]) hzα
        have hlt := prenexMatrix_freeVars_lt s z hz_mat
        cases hk : ((prenexKinds s).map qkindToBool).getD z false
        · have hzall := (hmem_all z).mpr ⟨hlt, hk⟩
          rw [hallQ_eq]
          exact ⟨(.all, z), List.mem_append_right _ (List.mem_map.mpr ⟨z, hzall, rfl⟩), rfl⟩
        · have hzex := (hmem_ex z).mpr ⟨hlt, hk⟩
          rw [hexQ_eq]
          exact ⟨(.ex, z), List.mem_append_left _ (List.mem_map.mpr ⟨z, hzex, rfl⟩), rfl⟩
      rw [models_applyPrefix_bigOr_iff hOr (exQ ++ allQ) α₀ rest hcl_bigOr]
      have hdisj_equiv :
          ((applyPrefix (exQ ++ allQ) α₀).Models B ∨
            ∃ ψ ∈ rest, (applyPrefix (exQ ++ allQ) ψ).Models B) ↔
          ∃ α ∈ dnfList (prenexMatrix s), (applyPrefix (exQ ++ allQ) α).Models B := by
        simp [hdnf]
      rw [hdisj_equiv]
      have hconj_iff : ∀ α ∈ dnfList (prenexMatrix s),
          (applyPrefix (exQ ++ allQ) α).Models B ↔
          ∃ assign : ℕ → B,
            α.evalQF v
              (evalAtomFinite v e ((prenexKinds s).map qkindToBool,
                (List.range (prenexKinds s).length).map fun i => (e (assign i)).1)) = true := by
        intro α hα
        have hconj := isConj_of_mem_dnfList (prenexMatrix_isQF s) α hα
        have hsub := freeVars_subset_of_mem_dnfList (prenexMatrix_isQF s) α hα
        have hclα : (applyPrefix (exQ ++ allQ) α).Closed := by
          rw [closed_applyPrefix_iff_ex]
          intro z hz
          have hlt := prenexMatrix_freeVars_lt s z (hsub hz)
          cases hk : ((prenexKinds s).map qkindToBool).getD z false
          · rw [hallQ_eq]
            exact ⟨(.all, z), List.mem_append_right _
              (List.mem_map.mpr ⟨z, (hmem_all z).mpr ⟨hlt, hk⟩, rfl⟩), rfl⟩
          · rw [hexQ_eq]
            exact ⟨(.ex, z), List.mem_append_left _
              (List.mem_map.mpr ⟨z, (hmem_ex z).mpr ⟨hlt, hk⟩, rfl⟩), rfl⟩
        let ρ₀ : ℕ → B := fun _ => Classical.arbitrary B
        rw [PEFFormula.models_iff_realize_of_closed hclα ρ₀, applyPrefix_append, hexQ_eq,
          realize_applyPrefix_ex_list exs _ ρ₀ hnd_ex]
        constructor
        · rintro ⟨f, _, hf⟩
          refine ⟨f, ?_⟩
          rw [hallQ_eq] at hf
          have hatom : ∀ {n} (r : L.Relations n) (args : Fin n → ℕ),
              (∀ i, args i < (prenexKinds s).length) →
              (evalAtomFinite v e ((prenexKinds s).map qkindToBool,
                (List.range (prenexKinds s).length).map fun i => (e (f i)).1)
                (v.index ⟨n, r⟩) (List.ofFn args) = true ↔
              ∀ σ : ℕ → B, (∀ z, z ∉ alls → σ z = f z) →
                Structure.RelMap r (fun i => σ (args i))) := by
            intro n r args hbound
            rw [evalAtomFinite_eq_true_iff]
            constructor
            · intro h σ hσ
              apply h σ
              intro z hz
              have hlt : z < (prenexKinds s).length := by
                by_contra hge
                rw [List.getD_eq_default _ _ (by simp; omega)] at hz
                exact Bool.noConfusion hz
              have hnotAll : z ∉ alls := fun hmem => by
                have := ((hmem_all z).mp hmem).2; rw [hz] at this; exact Bool.noConfusion this
              rw [hσ z hnotAll]
              have hget : ((List.range (prenexKinds s).length).map fun i => (e (f i)).1).getD z 0 =
                  (e (f z)).1 := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt,
                  Option.map_some, Option.getD_some]
              have hlt_e : (e (f z)).1 < Fintype.card B := (e (f z)).2
              rw [hget]
              simp [clampFin, hlt_e]
            · intro h σ hσ
              let σ' : ℕ → B := fun z => if z ∈ alls then σ z else f z
              have hσ'_agree : ∀ z, z ∉ alls → σ' z = f z := fun z hz => by simp [σ', hz]
              have hrel := h σ' hσ'_agree
              have heq : (fun i => σ (args i)) = (fun i => σ' (args i)) := by
                funext i
                dsimp only [σ']
                by_cases hall : args i ∈ alls
                · simp only [hall, ↓reduceIte]
                · simp only [hall, ↓reduceIte]
                  have hex : ((prenexKinds s).map qkindToBool).getD (args i) false = true := by
                    cases hk : ((prenexKinds s).map qkindToBool).getD (args i) false
                    · exact absurd ((hmem_all (args i)).mpr ⟨hbound i, hk⟩) hall
                    · rfl
                  rw [hσ (args i) hex]
                  have hget : ((List.range (prenexKinds s).length).map fun j =>
                      (e (f j)).1).getD (args i) 0 = (e (f (args i))).1 := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                      List.getElem?_range (hbound i), Option.map_some, Option.getD_some]
                  have hlt_e : (e (f (args i))).1 < Fintype.card B := (e (f (args i))).2
                  rw [hget]; simp [clampFin, hlt_e]
              rw [heq]; exact hrel
          exact (realize_all_isConj_iff v alls hnd_all _ f (prenexKinds s).length hatom hconj
            fun z hz => prenexMatrix_freeVars_lt s z (hsub hz)).mp hf
        · rintro ⟨assign, hassign⟩
          let f : ℕ → B := fun z => if z ∈ exs then assign z else ρ₀ z
          refine ⟨f, fun z hz => by simp [f, hz], ?_⟩
          rw [hallQ_eq]
          have hweq : ((List.range (prenexKinds s).length).map fun i => (e (assign i)).1) =
              ((List.range (prenexKinds s).length).map fun i => (e (assign i)).1) := rfl
          have hatom : ∀ {n} (r : L.Relations n) (args : Fin n → ℕ),
              (∀ i, args i < (prenexKinds s).length) →
              (evalAtomFinite v e ((prenexKinds s).map qkindToBool,
                (List.range (prenexKinds s).length).map fun i => (e (assign i)).1)
                (v.index ⟨n, r⟩) (List.ofFn args) = true ↔
              ∀ σ : ℕ → B, (∀ z, z ∉ alls → σ z = f z) →
                Structure.RelMap r (fun i => σ (args i))) := by
            intro n r args hbound
            rw [evalAtomFinite_eq_true_iff]
            constructor
            · intro h σ hσ
              apply h σ
              intro z hz
              have hlt : z < (prenexKinds s).length := by
                by_contra hge
                rw [List.getD_eq_default _ _ (by simp; omega)] at hz
                exact Bool.noConfusion hz
              have hnotAll : z ∉ alls := fun hmem => by
                have := ((hmem_all z).mp hmem).2; rw [hz] at this; exact Bool.noConfusion this
              have hzex : z ∈ exs := (hmem_ex z).mpr ⟨hlt, hz⟩
              rw [hσ z hnotAll]
              simp only [f, hzex, ↓reduceIte]
              have hget : ((List.range (prenexKinds s).length).map fun i =>
                  (e (assign i)).1).getD z 0 = (e (assign z)).1 := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt,
                  Option.map_some, Option.getD_some]
              have hlt_e : (e (assign z)).1 < Fintype.card B := (e (assign z)).2
              rw [hget]; simp [clampFin, hlt_e]
            · intro h σ hσ
              let σ' : ℕ → B := fun z => if z ∈ alls then σ z else f z
              have hrel := h σ' (fun z hz => by simp [σ', hz])
              have heq : (fun i => σ (args i)) = (fun i => σ' (args i)) := by
                funext i
                dsimp only [σ']
                by_cases hall : args i ∈ alls
                · simp only [hall, ↓reduceIte]
                · simp only [hall, ↓reduceIte]
                  have hex : ((prenexKinds s).map qkindToBool).getD (args i) false = true := by
                    cases hk : ((prenexKinds s).map qkindToBool).getD (args i) false
                    · exact absurd ((hmem_all (args i)).mpr ⟨hbound i, hk⟩) hall
                    · rfl
                  have hzex : args i ∈ exs := (hmem_ex (args i)).mpr ⟨hbound i, hex⟩
                  rw [hσ (args i) hex]
                  simp only [f, hzex, ↓reduceIte]
                  have hget : ((List.range (prenexKinds s).length).map fun j =>
                      (e (assign j)).1).getD (args i) 0 = (e (assign (args i))).1 := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                      List.getElem?_range (hbound i), Option.map_some, Option.getD_some]
                  have hlt_e : (e (assign (args i))).1 < Fintype.card B := (e (assign (args i))).2
                  rw [hget]; simp [clampFin, hlt_e]
              rw [heq]; exact hrel
          have hconj_bound : ∀ {β : PEFFormula L}, IsConj β →
              (∀ z ∈ β.freeVars, z < (prenexKinds s).length) →
              ((applyPrefix (alls.map (.all, ·)) β).Realize B f ↔
                β.evalQF v (evalAtomFinite v e ((prenexKinds s).map qkindToBool,
                  (List.range (prenexKinds s).length).map fun i => (e (assign i)).1)) = true) := by
            intro β
            induction β with
            | rel r args =>
              intro _ hbv
              rw [realize_applyPrefix_all_list alls _ f hnd_all]
              exact (hatom r args fun i => hbv (args i)
                (by simp)).symm
            | and β₁ β₂ ih₁ ih₂ =>
              intro ⟨hc₁, hc₂⟩ hbv
              rw [realize_applyPrefix_all_list alls _ f hnd_all]
              simp only [PEFFormula.realize_and, forall_and, PEFFormula.evalQF_and,
                Bool.and_eq_true]
              rw [← realize_applyPrefix_all_list alls β₁ f hnd_all,
                ← realize_applyPrefix_all_list alls β₂ f hnd_all]
              exact and_congr
                (ih₁ hc₁ fun z hz => hbv z (by simp [hz]))
                (ih₂ hc₂ fun z hz => hbv z (by simp [hz]))
            | or _ _ | all _ _ | ex _ _ => intro h; exact False.elim h
          exact (hconj_bound hconj fun z hz => prenexMatrix_freeVars_lt s z (hsub hz)).mpr hassign
      constructor
      · rintro ⟨α, hα, hmodα⟩
        obtain ⟨assign, hassign⟩ := (hconj_iff α hα).mp hmodα
        exact ⟨assign, (evalQF_iff_exists_dnfList v _ (prenexMatrix_isQF s)).mpr
          ⟨α, hα, hassign⟩⟩
      · rintro ⟨assign, hassign⟩
        obtain ⟨α, hα, hαev⟩ := (evalQF_iff_exists_dnfList v _ (prenexMatrix_isQF s)).mp hassign
        exact ⟨α, hα, (hconj_iff α hα).mpr ⟨assign, hαev⟩⟩
  -- Apply `mem_NP_of_check` with witness decoder `Decoder.list Decoder.nat`
  let p : Polynomial ℕ := Polynomial.C (2 * m + 1) * Polynomial.X
  refine mem_NP_of_check (p :=
    p) (Decoder.list Decoder.nat) hcheck (fun s w hw => ?_) (fun s hs => ?_)
  · -- Soundness: turn arbitrary `w : List ℕ` into `assign : ℕ → B`
    let assign : ℕ → B := fun i => e.symm (clampFin hm (w.getD i 0))
    have hcheck' : (prenexMatrix s).evalQF v
        (evalAtomFinite v e ((prenexKinds s).map qkindToBool, w)) = true := by
      simpa [check, evalQFTokens_tokens v _ (prenexMatrix_isQF s)] using hw
    -- `w` and `(List.range q).map (fun i => (e (assign i)).1)` agree on every `i < q`
    have heq_eval : ∀ {β : PEFFormula L}, β.IsQF →
        (∀ z ∈ β.freeVars, z < (prenexKinds s).length) →
        β.evalQF v (evalAtomFinite v e ((prenexKinds s).map qkindToBool, w)) =
        β.evalQF v (evalAtomFinite v e ((prenexKinds s).map qkindToBool,
          (List.range (prenexKinds s).length).map fun i => (e (assign i)).1)) := by
      intro β
      induction β with
      | rel r args =>
        intro _ hbv
        apply Bool.eq_iff_iff.mpr
        simp only [PEFFormula.evalQF_rel]
        rw [evalAtomFinite_eq_true_iff, evalAtomFinite_eq_true_iff]
        have hclamp : ∀ z, ((prenexKinds s).map qkindToBool).getD z false = true →
            clampFin hm (w.getD z 0) =
            clampFin hm (((List.range (prenexKinds s).length).map fun i =>
              (e (assign i)).1).getD z 0) := by
          intro z hz
          have hlt : z < (prenexKinds s).length := by
            by_contra hge
            rw [List.getD_eq_default _ _ (by simp; omega)] at hz
            exact Bool.noConfusion hz
          have hget : ((List.range (prenexKinds s).length).map fun i =>
              (e (assign i)).1).getD z 0 = (clampFin hm (w.getD z 0)).1 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt,
              Option.map_some, Option.getD_some]
            simp [assign]
          rw [hget]
          simp [clampFin]
        constructor <;> intro h σ hσ <;> apply h σ <;> intro z hz
        · rw [hσ z hz, ← hclamp z hz]
        · rw [hσ z hz, hclamp z hz]
      | and β₁ β₂ ih₁ ih₂ =>
        intro ⟨h₁, h₂⟩ hbv
        simp only [PEFFormula.evalQF_and]
        rw [ih₁ h₁ fun z hz => hbv z (by simp [hz]),
          ih₂ h₂ fun z hz => hbv z (by simp [hz])]
      | or β₁ β₂ ih₁ ih₂ =>
        intro ⟨h₁, h₂⟩ hbv
        simp only [PEFFormula.evalQF_or]
        rw [ih₁ h₁ fun z hz => hbv z (by simp [hz]),
          ih₂ h₂ fun z hz => hbv z (by simp [hz])]
      | all _ _ | ex _ _ => intro h; exact False.elim h
    exact (hsem s).mpr ⟨assign, by
      rw [← heq_eval (prenexMatrix_isQF s) (prenexMatrix_freeVars_lt s)]; exact hcheck'⟩
  · -- Completeness + linear witness length bound
    obtain ⟨assign, hassign⟩ := (hsem s).mp hs
    let w : List ℕ := (List.range (prenexKinds s).length).map fun i => (e (assign i)).1
    refine ⟨w, ?_, ?_⟩
    · simpa [check, evalQFTokens_tokens v _ (prenexMatrix_isQF s)] using hassign
    · have hlen_elem : ∀ x ∈ w, (encNat x).length ≤ m := by
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨i, _, rfl⟩ := hx
        have hlt : (e (assign i)).1 < m := (e (assign i)).2
        have hlog : (encNat (e (assign i)).1).length ≤ Nat.log2 m + 1 :=
          length_encNat_le_log2 (le_of_lt hlt)
        have hlogm : Nat.log2 m < m :=
          (Nat.log2_lt (Nat.ne_of_gt hm)).mpr Nat.lt_two_pow_self
        omega
      have hlist : ∀ (l : List ℕ), (∀ x ∈ l, (encNat x).length ≤ m) →
          (encList encNat l).length ≤ (2 * m + 1) * l.length := by
        intro l
        induction l with
        | nil => intro _; simp [encList_nil]
        | cons a l ih =>
          intro hall
          have ha := hall a List.mem_cons_self
          have hl := ih fun x hx => hall x (List.mem_cons_of_mem _ hx)
          rw [encList_cons, List.length_append, length_frame, List.length_cons]
          nlinarith
      have h1 := hlist w hlen_elem
      have h2 : w.length ≤ (encPEFSentence v s).length := by
        calc w.length = (prenexKinds s).length := by simp [w]
          _ ≤ s.formula.size := prenexKinds_length_le s
          _ ≤ (encPEFSentence v s).length := size_le_encPEFSentence v s
      simp only [p, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      exact h1.trans (Nat.mul_le_mul_left (2 * m + 1) h2)

/-- **Lemma `lem:coNP-finite`** (`main.tex:310-313`, without the unused `BreaksOr` hypothesis):
if `B` is a finite nonempty structure over a finite relational vocabulary `v` and no positive
equality-free sentence breaks `∧` on `B`, then `MC(B) ∈ coNP`. -/
theorem mem_coNP_MC_of_finite_not_breaksAnd
    {L : Language.{0, 0}} [L.IsRelational] (v : Vocabulary L)
    {B : Type*} [Finite B] [Nonempty B] [S : L.Structure B]
    (hAnd : ¬ BreaksAnd L B) :
    MC L B ∈ coNP (encPEFSentence v) := by
  have hOrDual : ¬ @BreaksOr L B (@dualStructure L _ B S) := by
    rwa [breaksOr_dual_iff]
  have hNP : @MC L B (@dualStructure L _ B S) ∈ NP (encPEFSentence v) :=
    @mem_NP_MC_of_finite_not_breaksOr L v B _ _ (@dualStructure L _ B S) hOrDual
  have hco := (@mem_NP_MC_iff_mem_coNP_dual L _ v B _ (@dualStructure L _ B S)).mp hNP
  rwa [dualStructure_dualStructure] at hco

/-- **Finite Tetrachotomy Corollary** (`main.tex:317-325`): for every finite nonempty structure
`B` over a finite relational vocabulary `v`, `MC(B)` is classified cleanly by whether `∧` and `∨`
break on `B`:
* neither breaks: `MC(B) ∈ L`;
* only `∧` breaks: `MC(B)` is `NP`-complete;
* only `∨` breaks: `MC(B)` is `coNP`-complete;
* both break: `MC(B)` is `PSPACE`-complete. -/
theorem finite_tetrachotomy
    {L : Language.{0, 0}} [L.IsRelational] (v : Vocabulary L)
    {B : Type*} [Finite B] [Nonempty B] [L.Structure B] :
    (¬ BreaksAnd L B ∧ ¬ BreaksOr L B → MC L B ∈ Cslib.Complexity.L (encPEFSentence v)) ∧
    (BreaksAnd L B ∧ ¬ BreaksOr L B → NPComplete (encPEFSentence v) (MC L B)) ∧
    (¬ BreaksAnd L B ∧ BreaksOr L B → coNPComplete (encPEFSentence v) (MC L B)) ∧
    (BreaksAnd L B ∧ BreaksOr L B → PSPACEComplete (encPEFSentence v) (MC L B)) := by
  refine ⟨fun ⟨hAnd, hOr⟩ => mem_L_MC_of_not_breaksAnd_not_breaksOr v hAnd hOr,
    fun ⟨hAnd, hOr⟩ => ⟨mem_NP_MC_of_finite_not_breaksOr v hOr, npHard_MC_of_breaksAnd v hAnd⟩,
    fun ⟨hAnd, hOr⟩ =>
      ⟨mem_coNP_MC_of_finite_not_breaksAnd v hAnd, coNPHard_MC_of_breaksOr v hOr⟩,
    fun ⟨hAnd, hOr⟩ =>
      ⟨mem_PSPACE_MC_of_finite v, pspaceHard_MC_of_breaksAnd_breaksOr v hAnd hOr⟩⟩

/-- Disjunctive form of the finite tetrachotomy (`main.tex:317-325`): for every finite nonempty
structure `B`, `MC(B)` is in `L`, `NP`-complete, `coNP`-complete, or `PSPACE`-complete. -/
theorem finite_tetrachotomy_or
    {L : Language.{0, 0}} [L.IsRelational] (v : Vocabulary L)
    {B : Type*} [Finite B] [Nonempty B] [L.Structure B] :
    MC L B ∈ Cslib.Complexity.L (encPEFSentence v) ∨
    NPComplete (encPEFSentence v) (MC L B) ∨
    coNPComplete (encPEFSentence v) (MC L B) ∨
    PSPACEComplete (encPEFSentence v) (MC L B) := by
  obtain ⟨h1, h2, h3, h4⟩ := finite_tetrachotomy v (B := B)
  by_cases hAnd : BreaksAnd L B <;> by_cases hOr : BreaksOr L B
  · exact Or.inr (Or.inr (Or.inr (h4 ⟨hAnd, hOr⟩)))
  · exact Or.inr (Or.inl (h2 ⟨hAnd, hOr⟩))
  · exact Or.inr (Or.inr (Or.inl (h3 ⟨hAnd, hOr⟩)))
  · exact Or.inl (h1 ⟨hAnd, hOr⟩)

end FiniteNP

end Papers.arxiv_2408_13840
