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
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.Hom.Basic
import Mathlib.ModelTheory.Fraisse
import Mathlib.ModelTheory.Order
import Mathlib.Data.Rat.Denumerable
import Mathlib.Tactic.Linarith

/-!
# Shared PEF Connectives, Substitution, and Order-Symmetry Tools

Shared positive equality-free logic lemmas used across equality languages (`Equality.lean`),
temporal languages (`Temporal.lean`), and expansions of the random graph (`RandomGraph.lean`):

* Finite conjunctions/disjunctions (`pefBigAnd`, `pefBigOr`) and capture-avoiding free-variable
  substitution (`PEFFormula.substFree`).
* **Lemma `lem:little-temp-1`** (`breaksOr_of_forall_disj_false_each`) and
  `breaksOr_of_pef_ne_definable`.
* Tuple-mapping extensions `exists_perm_rat_map_tuple` (`Equiv.Perm ℚ`) and
  `exists_orderIso_rat_map_tuple` (`ℚ ≃o ℚ`), plus automorphism invariance
  `realize_comp_of_rel_inv`.
* **Lemma `lem:little-temp-2`** (`pef_eq_or_ne_definable_of_orderIso_invariant`), proved
  unconditionally for every `OrderIso ℚ ℚ`-invariant structure on `ℚ` via `S_r`-symmetrization.
-/

public section

namespace Papers.arxiv_2408_13840

open FirstOrder FirstOrder.Language

/-! ### Shared PEF connectives, capture-avoiding substitution, and symmetry lemmas -/

section SharedPEFTools

variable {L : Language.{0, 0}}

/-- Nonempty finite disjunction `φ ∨ ψ₁ ∨ ... ∨ ψₖ`. -/
@[expose] def pefBigOr (φ : PEFFormula L) : List (PEFFormula L) → PEFFormula L
  | [] => φ
  | ψ :: rest => φ.or (pefBigOr ψ rest)

/-- Nonempty finite conjunction `φ ∧ ψ₁ ∧ ... ∧ ψₖ`. -/
@[expose] def pefBigAnd (φ : PEFFormula L) : List (PEFFormula L) → PEFFormula L
  | [] => φ
  | ψ :: rest => φ.and (pefBigAnd ψ rest)

theorem mem_freeVars_pefBigOr {x : ℕ} :
    ∀ (φ : PEFFormula L) (rest : List (PEFFormula L)),
      x ∈ (pefBigOr φ rest).freeVars ↔ x ∈ φ.freeVars ∨ ∃ ψ ∈ rest, x ∈ ψ.freeVars
  | φ, [] => by simp [pefBigOr]
  | φ, ψ :: rest => by
    simp only [pefBigOr, PEFFormula.freeVars, Finset.mem_union, mem_freeVars_pefBigOr ψ rest,
      List.mem_cons, exists_eq_or_imp]

theorem realize_pefBigOr {B : Type*} [L.Structure B] (ρ : ℕ → B) :
    ∀ (φ : PEFFormula L) (rest : List (PEFFormula L)),
      (pefBigOr φ rest).Realize B ρ ↔ φ.Realize B ρ ∨ ∃ ψ ∈ rest, ψ.Realize B ρ
  | φ, [] => by simp [pefBigOr]
  | φ, ψ :: rest => by
    simp only [pefBigOr, PEFFormula.Realize, realize_pefBigOr ρ ψ rest, List.mem_cons,
      exists_eq_or_imp]

theorem mem_freeVars_pefBigAnd {x : ℕ} :
    ∀ (φ : PEFFormula L) (rest : List (PEFFormula L)),
      x ∈ (pefBigAnd φ rest).freeVars ↔ x ∈ φ.freeVars ∨ ∃ ψ ∈ rest, x ∈ ψ.freeVars
  | φ, [] => by simp [pefBigAnd]
  | φ, ψ :: rest => by
    simp only [pefBigAnd, PEFFormula.freeVars, Finset.mem_union, mem_freeVars_pefBigAnd ψ rest,
      List.mem_cons, exists_eq_or_imp]

theorem realize_pefBigAnd {B : Type*} [L.Structure B] (ρ : ℕ → B) :
    ∀ (φ : PEFFormula L) (rest : List (PEFFormula L)),
      (pefBigAnd φ rest).Realize B ρ ↔ φ.Realize B ρ ∧ ∀ ψ ∈ rest, ψ.Realize B ρ
  | φ, [] => by simp [pefBigAnd]
  | φ, ψ :: rest => by
    simp only [pefBigAnd, PEFFormula.Realize, realize_pefBigAnd ρ ψ rest, List.mem_cons,
      forall_eq_or_imp]

theorem freeVars_applyPrefix_iff :
    ∀ (qs : List (QKind × ℕ)) (φ : PEFFormula L) (x : ℕ),
      x ∈ (applyPrefix qs φ).freeVars ↔ x ∈ φ.freeVars ∧ ∀ q ∈ qs, q.2 ≠ x
  | [], φ, x => by simp
  | (qk, y) :: qs, φ, x => by
    cases qk <;>
    · simp only [applyPrefix, PEFFormula.freeVars, Finset.mem_erase,
        freeVars_applyPrefix_iff qs φ x, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun ⟨hxy, hf, hr⟩ => ⟨hf, fun hy => hxy hy.symm, hr⟩,
        fun ⟨hf, hy, hr⟩ => ⟨fun hxy => hy hxy.symm, hf, hr⟩⟩

theorem closed_applyPrefix_iff' (qs : List (QKind × ℕ)) (φ : PEFFormula L) :
    (applyPrefix qs φ).Closed ↔ ∀ x ∈ φ.freeVars, ∃ q ∈ qs, q.2 = x := by
  rw [PEFFormula.closed_iff, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h x hx
    have := h x
    rw [freeVars_applyPrefix_iff] at this
    push Not at this
    exact this hx
  · intro h x hx
    rw [freeVars_applyPrefix_iff] at hx
    obtain ⟨q, hq, hqx⟩ := h x hx.1
    exact hx.2 q hq hqx

/-- Auxiliary capture-avoiding substitution renaming bound variables sequentially from `next`. -/
private def substFreeAux (env : ℕ → ℕ) (next : ℕ) : PEFFormula L → PEFFormula L × ℕ
  | .rel r args => (.rel r (fun i => env (args i)), next)
  | .and φ ψ =>
      let p₁ := substFreeAux env next φ
      let p₂ := substFreeAux env p₁.2 ψ
      (p₁.1.and p₂.1, p₂.2)
  | .or φ ψ =>
      let p₁ := substFreeAux env next φ
      let p₂ := substFreeAux env p₁.2 ψ
      (p₁.1.or p₂.1, p₂.2)
  | .all x φ =>
      let p := substFreeAux (Function.update env x next) (next + 1) φ
      (.all next p.1, p.2)
  | .ex x φ =>
      let p := substFreeAux (Function.update env x next) (next + 1) φ
      (.ex next p.1, p.2)

private theorem substFreeAux_spec {B : Type*} [L.Structure B] :
    ∀ (φ : PEFFormula L) (env : ℕ → ℕ) (next : ℕ),
      (∀ z ∈ φ.freeVars, env z < next) →
      next ≤ (substFreeAux env next φ).2 ∧
      (substFreeAux env next φ).1.freeVars ⊆ φ.freeVars.image env ∧
      ∀ ρ : ℕ → B, (substFreeAux env next φ).1.Realize B ρ ↔ φ.Realize B (ρ ∘ env)
  | .rel r args, env, next, _ => by
    refine ⟨le_rfl, ?_, fun _ => Iff.rfl⟩
    intro z hz
    simp only [substFreeAux, PEFFormula.freeVars, Finset.mem_image, Finset.mem_univ, true_and]
      at hz ⊢
    obtain ⟨i, rfl⟩ := hz
    exact ⟨args i, ⟨i, rfl⟩, rfl⟩
  | .and φ ψ, env, next, hlt => by
    have h₁ := substFreeAux_spec (B := B) φ env next fun z hz =>
      hlt z (by simp [hz])
    have h₂ := substFreeAux_spec (B := B) ψ env (substFreeAux env next φ).2 fun z hz =>
      lt_of_lt_of_le (hlt z (by simp [hz])) h₁.1
    refine ⟨h₁.1.trans h₂.1, ?_, fun ρ => ?_⟩
    · simp only [substFreeAux, PEFFormula.freeVars_and, Finset.image_union]
      exact Finset.union_subset_union h₁.2.1 h₂.2.1
    · exact and_congr (h₁.2.2 ρ) (h₂.2.2 ρ)
  | .or φ ψ, env, next, hlt => by
    have h₁ := substFreeAux_spec (B := B) φ env next fun z hz =>
      hlt z (by simp [hz])
    have h₂ := substFreeAux_spec (B := B) ψ env (substFreeAux env next φ).2 fun z hz =>
      lt_of_lt_of_le (hlt z (by simp [hz])) h₁.1
    refine ⟨h₁.1.trans h₂.1, ?_, fun ρ => ?_⟩
    · simp only [substFreeAux, PEFFormula.freeVars_or, Finset.image_union]
      exact Finset.union_subset_union h₁.2.1 h₂.2.1
    · exact or_congr (h₁.2.2 ρ) (h₂.2.2 ρ)
  | .all x φ, env, next, hlt => by
    have hlt' : ∀ z ∈ φ.freeVars, Function.update env x next z < next + 1 := fun z hz => by
      by_cases hzx : z = x
      · subst hzx; simp
      · rw [Function.update_of_ne hzx]
        have := hlt z (by simp [hzx, hz]); omega
    have h := substFreeAux_spec (B := B) φ (Function.update env x next) (next + 1) hlt'
    refine ⟨Nat.le_of_succ_le h.1, ?_, fun ρ => ?_⟩
    · intro z hz
      simp only [substFreeAux, PEFFormula.freeVars_all, Finset.mem_erase] at hz
      have hmem := h.2.1 hz.2
      rw [Finset.mem_image] at hmem ⊢
      obtain ⟨w, hw, hwe⟩ := hmem
      by_cases hwx : w = x
      · subst hwx; simp at hwe; exact absurd hwe.symm hz.1
      · rw [Function.update_of_ne hwx] at hwe
        exact ⟨w, by simp [hwx, hw], hwe⟩
    · simp only [substFreeAux, PEFFormula.realize_all]
      refine forall_congr' fun a => (h.2.2 (Function.update ρ next a)).trans ?_
      apply φ.realize_congr
      intro z hz
      by_cases hzx : z = x
      · subst hzx; simp
      · have hne : env z ≠ next := by
          have := hlt z (by simp [hzx, hz]); omega
        simp [Function.update_of_ne hzx, Function.update_of_ne hne]
  | .ex x φ, env, next, hlt => by
    have hlt' : ∀ z ∈ φ.freeVars, Function.update env x next z < next + 1 := fun z hz => by
      by_cases hzx : z = x
      · subst hzx; simp
      · rw [Function.update_of_ne hzx]
        have := hlt z (by simp [hzx, hz]); omega
    have h := substFreeAux_spec (B := B) φ (Function.update env x next) (next + 1) hlt'
    refine ⟨Nat.le_of_succ_le h.1, ?_, fun ρ => ?_⟩
    · intro z hz
      simp only [substFreeAux, PEFFormula.freeVars_ex, Finset.mem_erase] at hz
      have hmem := h.2.1 hz.2
      rw [Finset.mem_image] at hmem ⊢
      obtain ⟨w, hw, hwe⟩ := hmem
      by_cases hwx : w = x
      · subst hwx; simp at hwe; exact absurd hwe.symm hz.1
      · rw [Function.update_of_ne hwx] at hwe
        exact ⟨w, by simp [hwx, hw], hwe⟩
    · simp only [substFreeAux, PEFFormula.realize_ex]
      refine exists_congr fun a => (h.2.2 (Function.update ρ next a)).trans ?_
      apply φ.realize_congr
      intro z hz
      by_cases hzx : z = x
      · subst hzx; simp
      · have hne : env z ≠ next := by
          have := hlt z (by simp [hzx, hz]); omega
        simp [Function.update_of_ne hzx, Function.update_of_ne hne]

/-- Capture-avoiding substitution of free variables in `φ` along an arbitrary map `g : ℕ → ℕ`. -/
def PEFFormula.substFree (g : ℕ → ℕ) (φ : PEFFormula L) : PEFFormula L :=
  (substFreeAux g (1 + φ.freeVars.sup g) φ).1

theorem PEFFormula.freeVars_substFree_subset (g : ℕ → ℕ) (φ : PEFFormula L) :
    (φ.substFree g).freeVars ⊆ φ.freeVars.image g := by
  let _ : L.Structure Unit := ⟨fun _ _ => (), fun _ _ => True⟩
  exact (substFreeAux_spec (B := Unit) φ g (1 + φ.freeVars.sup g) fun z hz => by
    have : g z ≤ φ.freeVars.sup g := Finset.le_sup hz; omega).2.1

theorem PEFFormula.realize_substFree {B : Type*} [L.Structure B] (g : ℕ → ℕ) (φ : PEFFormula L)
    (ρ : ℕ → B) : (φ.substFree g).Realize B ρ ↔ φ.Realize B (ρ ∘ g) :=
  (substFreeAux_spec (B := B) φ g (1 + φ.freeVars.sup g) fun z hz => by
    have : g z ≤ φ.freeVars.sup g := Finset.le_sup hz; omega).2.2 ρ

/-- **Lemma `lem:little-temp-1`** (`main.tex:765-772`, general form on any structure `B`):
if `∀ v̄ (φ₀ ∨ φ₁ ∨ ... ∨ φₘ)` is true on `B` while every individual `∀ v̄ φᵢ` is false on `B`,
then `∨` breaks on `B`. -/
theorem breaksOr_of_forall_disj_false_each {B : Type*} [L.Structure B]
    (vs : List ℕ) (φ₀ : PEFFormula L) (rest : List (PEFFormula L))
    (hcl : (applyPrefix (vs.map (.all, ·)) (pefBigOr φ₀ rest)).Closed)
    (htrue : (applyPrefix (vs.map (.all, ·)) (pefBigOr φ₀ rest)).Models B)
    (hfalse : ∀ ψ ∈ φ₀ :: rest, ¬ (applyPrefix (vs.map (.all, ·)) ψ).Models B) :
    BreaksOr L B := by
  by_contra hnotOr
  induction rest generalizing φ₀ with
  | nil => exact hfalse φ₀ List.mem_cons_self htrue
  | cons ψ rest ih =>
    have hsplit := (models_applyPrefix_or_iff hnotOr hcl).mp htrue
    rcases hsplit with hφ₀ | hrest
    · exact hfalse φ₀ List.mem_cons_self hφ₀
    · have hcl' : (applyPrefix (vs.map (.all, ·)) (pefBigOr ψ rest)).Closed := by
        rw [closed_applyPrefix_iff'] at hcl ⊢
        intro x hx
        exact hcl x (by simp [pefBigOr, hx])
      exact ih ψ hcl' hrest fun θ hθ => hfalse θ (List.mem_cons_of_mem _ hθ)

/-- If `x ≠ y` is definable by a positive equality-free formula over an infinite structure `B`,
then `∃ u ∃ v ∀ w (u ≠ w ∨ v ≠ w)` breaks `∨` on `B`. -/
theorem breaksOr_of_pef_ne_definable {B : Type*} [Infinite B] [L.Structure B]
    {neF : PEFFormula L}
    (hdef : ∀ ρ : ℕ → B, neF.Realize B ρ ↔ ρ 0 ≠ ρ 1) :
    BreaksOr L B := by
  let φ₁ := neF.substFree (fun k => if k = 0 then 0 else 2)
  let φ₂ := neF.substFree (fun k => if k = 0 then 1 else 2)
  let qs : List (QKind × ℕ) := [(.ex, 0), (.ex, 1), (.all, 2)]
  have hcl : (applyPrefix qs (φ₁.or φ₂)).Closed := by
    rw [closed_applyPrefix_iff']
    intro z hz
    simp only [PEFFormula.freeVars_or, Finset.mem_union] at hz
    rcases hz with h1 | h2
    · have h1' := PEFFormula.freeVars_substFree_subset _ neF h1
      rw [Finset.mem_image] at h1'
      obtain ⟨w, hw, rfl⟩ := h1'
      split_ifs
      · exact ⟨(.ex, 0), by simp [qs], rfl⟩
      · exact ⟨(.all, 2), by simp [qs], rfl⟩
    · have h2' := PEFFormula.freeVars_substFree_subset _ neF h2
      rw [Finset.mem_image] at h2'
      obtain ⟨w, hw, rfl⟩ := h2'
      split_ifs
      · exact ⟨(.ex, 1), by simp [qs], rfl⟩
      · exact ⟨(.all, 2), by simp [qs], rfl⟩
  have hreal₁ : ∀ ρ : ℕ → B, φ₁.Realize B ρ ↔ ρ 0 ≠ ρ 2 := fun ρ => by
    rw [PEFFormula.realize_substFree, hdef]; simp
  have hreal₂ : ∀ ρ : ℕ → B, φ₂.Realize B ρ ↔ ρ 1 ≠ ρ 2 := fun ρ => by
    rw [PEFFormula.realize_substFree, hdef]; simp
  have htrue : (applyPrefix qs (φ₁.or φ₂)).Models B := by
    intro ρ
    obtain ⟨a, _⟩ := Infinite.exists_notMem_finset (∅ : Finset B)
    obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset ({a} : Finset B)
    have hab : a ≠ b := fun h => hb (by simp [h])
    simp only [qs, applyPrefix_cons_ex, applyPrefix_cons_all, applyPrefix_nil,
      PEFFormula.realize_ex, PEFFormula.realize_all, PEFFormula.realize_or]
    refine ⟨a, b, fun c => ?_⟩
    rw [hreal₁, hreal₂]
    simp only [Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)]
    by_cases hca : a = c
    · right; subst hca; exact hab.symm
    · left; exact hca
  have hfalse₁ : ¬ (applyPrefix qs φ₁).Models B := by
    intro h
    obtain ⟨a₀⟩ := (inferInstance : Nonempty B)
    have h0 := h (fun _ => a₀)
    simp only [qs, applyPrefix_cons_ex, applyPrefix_cons_all, applyPrefix_nil,
      PEFFormula.realize_ex, PEFFormula.realize_all] at h0
    obtain ⟨a, b, hab⟩ := h0
    have hbad := (hreal₁ _).mp (hab a)
    simp only [Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)] at hbad
    exact hbad rfl
  have hfalse₂ : ¬ (applyPrefix qs φ₂).Models B := by
    intro h
    obtain ⟨a₀⟩ := (inferInstance : Nonempty B)
    have h0 := h (fun _ => a₀)
    simp only [qs, applyPrefix_cons_ex, applyPrefix_cons_all, applyPrefix_nil,
      PEFFormula.realize_ex, PEFFormula.realize_all] at h0
    obtain ⟨a, b, hab⟩ := h0
    have hbad := (hreal₂ _).mp (hab b)
    simp only [Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 2)] at hbad
    exact hbad rfl
  exact ⟨qs, φ₁, φ₂, hcl, htrue, hfalse₁, hfalse₂⟩

/-! ### Order-automorphism and permutation extension on `ℚ` -/

/-- Any two tuples in `ℚ` with the same equality pattern are mapped to each other by an
`Equiv.Perm ℚ`. -/
theorem exists_perm_rat_map_tuple {n : ℕ} (a b : Fin n → ℚ)
    (heq : ∀ i j : Fin n, a i = a j ↔ b i = b j) :
    ∃ σ : Equiv.Perm ℚ, ∀ i : Fin n, σ (a i) = b i := by
  classical
  let S : Finset ℚ := Finset.univ.image a
  let T : Finset ℚ := Finset.univ.image b
  have hwell : ∀ x ∈ S, ∃! y, ∃ i : Fin n, a i = x ∧ b i = y := by
    intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
    refine ⟨b i, ⟨i, hi, rfl⟩, ?_⟩
    rintro y ⟨j, hj, rfl⟩
    exact (heq j i).mp (hj.trans hi.symm)
  let f : S → T := fun x =>
    let i := Classical.choose (Finset.mem_image.mp x.2)
    ⟨b i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  have hf_val : ∀ (i : Fin n),
      (f ⟨a i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩).1 = b i := by
    intro i
    dsimp only [f]
    have hspec := Classical.choose_spec (Finset.mem_image.mp
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩ : a i ∈ S))
    exact (heq _ i).mp hspec.2
  have hf_bij : Function.Bijective f := by
    constructor
    · rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hfeq
      obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hx₂
      have h1 := hf_val i₁
      have h2 := hf_val i₂
      have hb : b i₁ = b i₂ := by
        have := congrArg Subtype.val hfeq; linarith [h1, h2]
      exact Subtype.ext ((heq i₁ i₂).mpr hb)
    · rintro ⟨y, hy⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨⟨a i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩, Subtype.ext (hf_val i)⟩
  let eST : { x : ℚ // x ∈ (S : Set ℚ) } ≃ { y : ℚ // y ∈ (T : Set ℚ) } :=
    Equiv.ofBijective f hf_bij
  have : Infinite { x : ℚ // x ∉ (S : Set ℚ) } :=
    ((S.finite_toSet).infinite_compl).to_subtype
  have : Infinite { y : ℚ // y ∉ (T : Set ℚ) } :=
    ((T.finite_toSet).infinite_compl).to_subtype
  let eCompl : { x : ℚ // x ∉ (S : Set ℚ) } ≃ { y : ℚ // y ∉ (T : Set ℚ) } :=
    (nonempty_equiv_of_countable (α := { x : ℚ // x ∉ (S : Set ℚ) })
      (β := { y : ℚ // y ∉ (T : Set ℚ) })).some
  let σ : Equiv.Perm ℚ := eST.subtypeCongr eCompl
  refine ⟨σ, fun i => ?_⟩
  have hmem : a i ∈ (S : Set ℚ) := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  simp only [σ, Equiv.subtypeCongr, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hmem,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl, eST, Equiv.ofBijective_apply]
  exact hf_val i

/-- Any two tuples in `ℚ` with the same strict-order pattern are mapped to each other by an
order automorphism `ℚ ≃o ℚ`. -/
theorem exists_orderIso_rat_map_tuple {n : ℕ} (a b : Fin n → ℚ)
    (hord : ∀ i j : Fin n, a i < a j ↔ b i < b j) :
    ∃ σ : ℚ ≃o ℚ, ∀ i : Fin n, σ (a i) = b i := by
  classical
  have heq : ∀ i j : Fin n, a i = a j ↔ b i = b j := fun i j => by
    constructor
    · intro h
      have h1 : ¬ a i < a j := by rw [h]; exact lt_irrefl _
      have h2 : ¬ a j < a i := by rw [h]; exact lt_irrefl _
      have h1' := mt (hord i j).mpr h1
      have h2' := mt (hord j i).mpr h2
      exact le_antisymm (le_of_not_gt h2') (le_of_not_gt h1')
    · intro h
      have h1 : ¬ b i < b j := by rw [h]; exact lt_irrefl _
      have h2 : ¬ b j < b i := by rw [h]; exact lt_irrefl _
      have h1' := mt (hord i j).mp h1
      have h2' := mt (hord j i).mp h2
      exact le_antisymm (le_of_not_gt h2') (le_of_not_gt h1')
  have hle : ∀ i j : Fin n, a i ≤ a j ↔ b i ≤ b j := fun i j => by
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, hord i j, heq i j]
  let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
  have _ : Language.order.OrderedStructure ℚ := ⟨fun _ => Iff.rfl⟩
  let S : Language.order.Substructure ℚ :=
    { carrier := Set.range a
      fun_mem := fun f _ => Empty.elim f }
  have hSfg : S.FG := by
    rw [Substructure.fg_iff_structure_fg, Structure.fg_iff_finite]
    exact Set.finite_range a
  let emb : S ↪[Language.order] ℚ :=
    { toFun := fun x => b (Classical.choose x.2)
      inj' := by
        rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hfeq
        have h1 := Classical.choose_spec hx₁
        have h2 := Classical.choose_spec hx₂
        exact Subtype.ext (h1.symm.trans (((heq _ _).mpr hfeq).trans h2))
      map_fun' := fun f _ => Empty.elim f
      map_rel' := by
        rintro _ ⟨⟩ x
        let i0 := Classical.choose (x 0).2
        let i1 := Classical.choose (x 1).2
        have h0 : a i0 = (x 0).1 := Classical.choose_spec (x 0).2
        have h1 : a i1 = (x 1).1 := Classical.choose_spec (x 1).2
        change b i0 ≤ b i1 ↔ (x 0).1 ≤ (x 1).1
        rw [← h0, ← h1, ← hle] }
  obtain ⟨g, hg⟩ := (Language.isFraisseLimit_of_countable_nonempty_dlo ℚ).ultrahomogeneous
    S hSfg emb
  let σ : ℚ ≃o ℚ :=
    { toEquiv := g.toEquiv
      map_rel_iff' := fun {x y} => by
        change g x ≤ g y ↔ x ≤ y
        exact g.map_rel' (r := Language.orderRel.le) (x := ![x, y]) }
  refine ⟨σ, fun i => ?_⟩
  have hmem : a i ∈ S := ⟨i, rfl⟩
  have hgi := congrArg (fun (e : S ↪[Language.order] ℚ) => e ⟨a i, hmem⟩) hg
  have hch := Classical.choose_spec hmem
  exact hgi.symm.trans ((heq _ i).mp hch)

/-- Any automorphism of `L` on `B` preserves `PEFFormula.Realize`. -/
theorem realize_comp_of_rel_inv {B : Type*} [L.Structure B] (σ : Equiv.Perm B)
    (hinv : ∀ {n} (r : L.Relations n) (a : Fin n → B),
      Structure.RelMap r (σ ∘ a) ↔ Structure.RelMap r a) :
    ∀ (φ : PEFFormula L) (ρ : ℕ → B), φ.Realize B (σ ∘ ρ) ↔ φ.Realize B ρ
  | .rel r args, ρ => hinv r (fun i => ρ (args i))
  | .and φ ψ, ρ => and_congr (realize_comp_of_rel_inv σ hinv φ ρ)
      (realize_comp_of_rel_inv σ hinv ψ ρ)
  | .or φ ψ, ρ => or_congr (realize_comp_of_rel_inv σ hinv φ ρ)
      (realize_comp_of_rel_inv σ hinv ψ ρ)
  | .all x φ, ρ => by
    simp only [PEFFormula.Realize]
    constructor
    · intro h a
      have hupd : σ ∘ Function.update ρ x a = Function.update (σ ∘ ρ) x (σ a) := by
        funext z; by_cases hzx : z = x <;> simp [hzx]
      exact (realize_comp_of_rel_inv σ hinv φ (Function.update ρ x a)).mp (by
        rw [hupd]; exact h (σ a))
    · intro h b
      have hupd : σ ∘ Function.update ρ x (σ.symm b) = Function.update (σ ∘ ρ) x b := by
        funext z; by_cases hzx : z = x <;> simp [hzx]
      rw [← hupd]
      exact (realize_comp_of_rel_inv σ hinv φ (Function.update ρ x (σ.symm b))).mpr (h (σ.symm b))
  | .ex x φ, ρ => by
    simp only [PEFFormula.realize_ex]
    constructor
    · rintro ⟨b, hb⟩
      have hupd : σ ∘ Function.update ρ x (σ.symm b) = Function.update (σ ∘ ρ) x b := by
        funext z; by_cases hzx : z = x <;> simp [hzx]
      rw [← hupd] at hb
      exact ⟨σ.symm b, (realize_comp_of_rel_inv σ hinv φ (Function.update ρ x (σ.symm b))).mp hb⟩
    · rintro ⟨a, ha⟩
      have hupd : σ ∘ Function.update ρ x a = Function.update (σ ∘ ρ) x (σ a) := by
        funext z; by_cases hzx : z = x <;> simp [hzx]
      exact ⟨σ a, by rw [← hupd]; exact (realize_comp_of_rel_inv σ hinv φ _).mpr ha⟩

/-- **Lemma `lem:little-temp-2`** (`main.tex:774-784`, proved unconditionally for every
`OrderIso ℚ ℚ`-invariant structure `B` on `ℚ`, covering both equality and temporal languages):
if a positive equality-free formula `Φ` in free variables `0, ..., n - 1` holds on every injective
`n`-tuple, is invariant under `OrderIso ℚ ℚ`, and fails on some `n`-tuple, then at least one of
`=` or `≠` is positive equality-free definable on `ℚ`. -/
theorem pef_eq_or_ne_definable_of_orderIso_invariant [L.Structure ℚ]
    (hinv : ∀ {k} (r : L.Relations k) (σ : ℚ ≃o ℚ) (a : Fin k → ℚ),
      Structure.RelMap r (σ ∘ a) ↔ Structure.RelMap r a)
    {n : ℕ} (Φ : PEFFormula L) (hfree : Φ.freeVars ⊆ Finset.range n)
    (hinj : ∀ a : Fin n → ℚ, Function.Injective a →
      Φ.Realize ℚ (fun k => if h : k < n then a ⟨k, h⟩ else 0))
    (hfail : ∃ a : Fin n → ℚ, ¬ Φ.Realize ℚ (fun k => if h : k < n then a ⟨k, h⟩ else 0)) :
    (∃ eqF : PEFFormula L, eqF.freeVars ⊆ {0, 1} ∧
      ∀ ρ : ℕ → ℚ, eqF.Realize ℚ ρ ↔ ρ 0 = ρ 1) ∨
    (∃ neF : PEFFormula L, neF.freeVars ⊆ {0, 1} ∧
      ∀ ρ : ℕ → ℚ, neF.Realize ℚ ρ ↔ ρ 0 ≠ ρ 1) := by
  classical
  let toEnv (a : Fin n → ℚ) : ℕ → ℚ := fun k => if h : k < n then a ⟨k, h⟩ else 0
  have hreal_ord : ∀ (σ : ℚ ≃o ℚ) (a : Fin n → ℚ),
      Φ.Realize ℚ (toEnv (σ ∘ a)) ↔ Φ.Realize ℚ (toEnv a) := fun σ a => by
    have h1 := realize_comp_of_rel_inv σ.toEquiv (fun r x => hinv r σ x) Φ (toEnv a)
    refine (Φ.realize_congr fun z hz => ?_).trans h1
    have hzn : z < n := Finset.mem_range.mp (hfree hz)
    simp [toEnv, hzn]
  have hn2 : 2 ≤ n := by
    obtain ⟨a, ha⟩ := hfail
    by_contra hlt
    have hinj_a : Function.Injective a := fun i j _ => by omega
    exact ha (hinj a hinj_a)
  have hconst_inv : ∀ c : ℚ, Φ.Realize ℚ (toEnv fun _ => c) ↔ Φ.Realize ℚ (toEnv fun _ => 0) := by
    intro c
    obtain ⟨σ, hσ⟩ := exists_orderIso_rat_map_tuple (fun _ : Fin 1 => (0 : ℚ)) (fun _ => c)
      (fun _ _ => by simp)
    have heq : toEnv (fun _ => c) = toEnv (σ ∘ fun _ => 0) := by
      funext k; simp only [toEnv]; split_ifs
      · exact (hσ 0).symm
      · rfl
    rw [heq]
    exact hreal_ord σ (fun _ => 0)
  by_cases hdiag : Φ.Realize ℚ (toEnv fun _ => 0)
  · -- Case 1: `Φ(0, ..., 0)` is true. Choose a tuple with minimum number `r` of distinct values
    -- where `Φ` is false, then take `⋀_{π ∈ S_r}` of the induced `r`-ary formula to define
    -- `⋁_{i ≠ j} u_i = u_j`, and universally quantify `u_2, ..., u_{r-1}` to define `u_0 = u_1`.
    left
    have hex_r : ∃ r : ℕ, ∃ a : Fin n → ℚ,
        (Finset.univ.image a).card = r ∧ ¬ Φ.Realize ℚ (toEnv a) := by
      obtain ⟨a, ha⟩ := hfail
      exact ⟨(Finset.univ.image a).card, a, rfl, ha⟩
    let r := Nat.find hex_r
    obtain ⟨a₀, hcard₀, hfail₀⟩ := Nat.find_spec hex_r
    change (Finset.univ.image a₀).card = r at hcard₀
    have hmin_r : ∀ a : Fin n → ℚ, (Finset.univ.image a).card < r → Φ.Realize ℚ (toEnv a) := by
      intro a hlt
      by_contra hf
      exact Nat.find_min hex_r hlt ⟨a, rfl, hf⟩
    have hr_ge2 : 2 ≤ r := by
      by_contra hlt
      have hpos : 0 < r := by
        rw [← hcard₀]
        exact Finset.card_pos.mpr ⟨a₀ ⟨0, by omega⟩, Finset.mem_image.mpr ⟨⟨0, by omega⟩,
          Finset.mem_univ _, rfl⟩⟩
      have hr1 : r = 1 := by omega
      rw [hr1] at hcard₀
      obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard₀
      have ha_eq : a₀ = fun _ => c := by
        funext i
        have : a₀ i ∈ ({c} : Finset ℚ) := hc ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
        exact Finset.mem_singleton.mp this
      rw [ha_eq, hconst_inv c] at hfail₀
      exact hfail₀ hdiag
    -- Order-enumeration of the `r` distinct values of `a₀`
    let vals : Finset ℚ := Finset.univ.image a₀
    let eVals : Fin r ≃o vals := vals.orderIsoOfFin hcard₀
    let cls : Fin n → Fin r := fun i =>
      eVals.symm ⟨a₀ i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
    have hcls_val : ∀ i : Fin n, (eVals (cls i)).1 = a₀ i := fun i => by
      simp [cls]
    let g₀ : ℕ → ℕ := fun k => if h : k < n then (cls ⟨k, h⟩).1 else 0
    let θ : PEFFormula L := Φ.substFree g₀
    have hθ_free : θ.freeVars ⊆ Finset.range r := by
      intro z hz
      have h1 := PEFFormula.freeVars_substFree_subset g₀ Φ hz
      rw [Finset.mem_image] at h1
      obtain ⟨w, hw, rfl⟩ := h1
      have hwn : w < n := Finset.mem_range.mp (hfree hw)
      simp [g₀, hwn]
    have hθ_noninj : ∀ ρ : ℕ → ℚ,
        (∃ i j : Fin r, i ≠ j ∧ ρ i.1 = ρ j.1) → θ.Realize ℚ ρ := by
      intro ρ ⟨i, j, hij, hρij⟩
      rw [PEFFormula.realize_substFree]
      let a' : Fin n → ℚ := fun k => ρ (cls k).1
      have heq_env : ∀ z ∈ Φ.freeVars, (ρ ∘ g₀) z = toEnv a' z := fun z hz => by
        have hzn : z < n := Finset.mem_range.mp (hfree hz)
        simp [g₀, toEnv, a', hzn]
      rw [Φ.realize_congr heq_env]
      apply hmin_r a'
      have hsub : Finset.univ.image a' ⊆ (Finset.univ.erase j).image (fun u : Fin r => ρ u.1) := by
        intro y hy
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
        by_cases hkj : cls k = j
        · exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩,
            by dsimp only [a']; rw [hkj, hρij]⟩
        · exact Finset.mem_image.mpr ⟨cls k, Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ _⟩, rfl⟩
      calc (Finset.univ.image a').card
          ≤ ((Finset.univ.erase j).image (fun u : Fin r => ρ u.1)).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ.erase j).card := Finset.card_image_le
        _ = r - 1 := by simp
        _ < r := by omega
    have hθ_inc : ∀ ρ : ℕ → ℚ,
        (∀ i j : Fin r, i < j → ρ i.1 < ρ j.1) → ¬ θ.Realize ℚ ρ := by
      intro ρ hinc
      rw [PEFFormula.realize_substFree]
      let a' : Fin n → ℚ := fun k => ρ (cls k).1
      have heq_env : ∀ z ∈ Φ.freeVars, (ρ ∘ g₀) z = toEnv a' z := fun z hz => by
        have hzn : z < n := Finset.mem_range.mp (hfree hz)
        simp [g₀, toEnv, a', hzn]
      rw [Φ.realize_congr heq_env]
      have hord : ∀ i j : Fin n, a₀ i < a₀ j ↔ a' i < a' j := fun i j => by
        rw [← hcls_val i, ← hcls_val j]
        have h1 : (eVals (cls i)).1 < (eVals (cls j)).1 ↔ cls i < cls j := by
          exact eVals.lt_iff_lt
        rw [h1]
        constructor
        · exact hinc (cls i) (cls j)
        · intro hlt
          by_contra hnot
          rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hgt
          · dsimp only [a'] at hlt; rw [heq] at hlt; exact lt_irrefl _ hlt
          · exact lt_asymm hlt (hinc (cls j) (cls i) hgt)
      obtain ⟨σ, hσ⟩ := exists_orderIso_rat_map_tuple a₀ a' hord
      have ha'_eq : a' = σ ∘ a₀ := funext fun i => (hσ i).symm
      rw [ha'_eq, hreal_ord σ a₀]
      exact hfail₀
    -- Take conjunction over all `π : Equiv.Perm (Fin r)`
    let perms : List (Equiv.Perm (Fin r)) := (Finset.univ : Finset (Equiv.Perm (Fin r))).toList
    let permForm (π : Equiv.Perm (Fin r)) : PEFFormula L :=
      θ.substFree (fun k => if h : k < r then (π ⟨k, h⟩).1 else k)
    let Θ : PEFFormula L := pefBigAnd θ (perms.map permForm)
    have hΘ_free : Θ.freeVars ⊆ Finset.range r := by
      intro z hz
      rw [mem_freeVars_pefBigAnd] at hz
      rcases hz with h0 | ⟨ψ, hψ, hzψ⟩
      · exact hθ_free h0
      · rw [List.mem_map] at hψ
        obtain ⟨π, _, rfl⟩ := hψ
        have h1 := PEFFormula.freeVars_substFree_subset _ θ hzψ
        rw [Finset.mem_image] at h1
        obtain ⟨w, hw, rfl⟩ := h1
        have hwr : w < r := Finset.mem_range.mp (hθ_free hw)
        simp [hwr]
    have hΘ_iff : ∀ ρ : ℕ → ℚ,
        Θ.Realize ℚ ρ ↔ ∃ i j : Fin r, i ≠ j ∧ ρ i.1 = ρ j.1 := by
      intro ρ
      rw [realize_pefBigAnd]
      constructor
      · intro ⟨_, hall⟩
        by_contra hnot
        push Not at hnot
        let u : Fin r → ℚ := fun i => ρ i.1
        have hu_inj : Function.Injective u := fun i j hij => by
          by_contra hne; exact hnot i j hne hij
        let S' : Finset ℚ := Finset.univ.image u
        have hScard : S'.card = r := by
          rw [Finset.card_image_of_injective _ hu_inj, Finset.card_fin]
        let eS' : Fin r ≃o S' := S'.orderIsoOfFin hScard
        let fPerm : Fin r → Fin r := fun i =>
          Classical.choose (Finset.mem_image.mp (eS' i).2)
        have hfPerm_val : ∀ i : Fin r, u (fPerm i) = (eS' i).1 := fun i =>
          (Classical.choose_spec (Finset.mem_image.mp (eS' i).2)).2
        have hfPerm_inj : Function.Injective fPerm := fun i j hij => by
          apply eS'.injective
          apply Subtype.ext
          rw [← hfPerm_val i, ← hfPerm_val j, hij]
        let π : Equiv.Perm (Fin r) :=
          Equiv.ofBijective fPerm (Finite.injective_iff_bijective.mp hfPerm_inj)
        have hmem : permForm π ∈ perms.map permForm :=
          List.mem_map.mpr ⟨π, Finset.mem_toList.mpr (Finset.mem_univ π), rfl⟩
        have hrealπ := hall (permForm π) hmem
        rw [PEFFormula.realize_substFree] at hrealπ
        refine hθ_inc (ρ ∘ fun k => if h : k < r then (π ⟨k, h⟩).1 else k)
          (fun i j hij => ?_) hrealπ
        simp only [Function.comp_apply, i.2, j.2, ↓reduceDIte]
        change u (fPerm i) < u (fPerm j)
        rw [hfPerm_val i, hfPerm_val j]
        exact eS'.strictMono hij
      · intro ⟨i, j, hij, hρij⟩
        refine ⟨hθ_noninj ρ ⟨i, j, hij, hρij⟩, fun ψ hψ => ?_⟩
        rw [List.mem_map] at hψ
        obtain ⟨π, _, rfl⟩ := hψ
        rw [PEFFormula.realize_substFree]
        refine hθ_noninj _ ⟨π.symm i, π.symm j, fun h => hij (π.symm.injective h), ?_⟩
        simp [hρij]
    -- Universally quantify variables `2, ..., r - 1`
    let extraVars : List ℕ := (List.range (r - 2)).map (· + 2)
    let eqF : PEFFormula L := applyPrefix (extraVars.map (.all, ·)) Θ
    refine ⟨eqF, ?_, fun ρ => ?_⟩
    · intro z hz
      rw [freeVars_applyPrefix_iff] at hz
      have hzr : z < r := Finset.mem_range.mp (hΘ_free hz.1)
      have hge : z < 2 := by
        by_contra h2
        have hmem : (QKind.all, z) ∈ extraVars.map (QKind.all, ·) :=
          List.mem_map.mpr
            ⟨z, List.mem_map.mpr ⟨z - 2, List.mem_range.mpr (by omega), by omega⟩, rfl⟩
        exact hz.2 (QKind.all, z) hmem rfl
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    · have hextra_nd : extraVars.Nodup := by
        rw [List.nodup_map_iff (fun _ _ h => by omega)]
        exact List.nodup_range
      have hreal_all : ∀ (vs : List ℕ) (φ : PEFFormula L) (ρ : ℕ → ℚ),
          vs.Nodup →
          ((applyPrefix (vs.map (.all, ·)) φ).Realize ℚ ρ ↔
            ∀ f : ℕ → ℚ, (∀ z, z ∉ vs → f z = ρ z) → φ.Realize ℚ f) := by
        intro vs
        induction vs with
        | nil =>
          intro φ ρ _
          simp only [List.map_nil, applyPrefix_nil, List.not_mem_nil, not_false_eq_true,
            forall_true_left]
          exact ⟨fun h f hf => by have : f = ρ := funext hf; rwa [this], fun h => h ρ fun _ => rfl⟩
        | cons v vs ih =>
          intro φ ρ hnd
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, applyPrefix_cons_all, PEFFormula.realize_all]
          constructor
          · intro h f hf
            refine (ih φ (Function.update ρ v (f v)) hnd.2).mp (h (f v)) f fun z hz => ?_
            by_cases hzv : z = v
            · subst hzv; simp
            · rw [Function.update_of_ne hzv, hf z (by simp [hzv, hz])]
          · intro h a
            refine (ih φ (Function.update ρ v a) hnd.2).mpr fun f hf => h f fun z hz => ?_
            rw [List.mem_cons, not_or] at hz
            rw [hf z hz.2, Function.update_of_ne hz.1]
      rw [hreal_all extraVars Θ ρ hextra_nd]
      constructor
      · intro hall
        by_contra hne
        -- Pick `f` agreeing with `ρ` on `0, 1` and mapping `2, ..., r - 1` to fresh rationals
        let M : ℚ := max (|ρ 0|) (|ρ 1|) + 1
        let f : ℕ → ℚ := fun z => if 2 ≤ z ∧ z < r then M + (z : ℚ) else ρ z
        have hf_agree : ∀ z, z ∉ extraVars → f z = ρ z := fun z hz => by
          have hnot : ¬ (2 ≤ z ∧ z < r) := by
            rintro ⟨h1, h2⟩
            exact hz (List.mem_map.mpr ⟨z - 2, List.mem_range.mpr (by omega), by omega⟩)
          simp [f, hnot]
        obtain ⟨i, j, hij, hfij⟩ := (hΘ_iff f).mp (hall f hf_agree)
        have hf_lt : ∀ k : ℕ, k < 2 → ρ k < M := fun k hk => by
          have hle0 : ρ 0 ≤ |ρ 0| := le_abs_self _
          have hle1 : ρ 1 ≤ |ρ 1| := le_abs_self _
          have : k = 0 ∨ k = 1 := by omega
          rcases this with rfl | rfl
          · linarith [le_max_left |ρ 0| |ρ 1|]
          · linarith [le_max_right |ρ 0| |ρ 1|]
        by_cases hi2 : 2 ≤ i.1 <;> by_cases hj2 : 2 ≤ j.1
        · simp only [f, hi2, i.2, hj2, j.2, and_self, ↓reduceIte] at hfij
          have : (i.1 : ℚ) = (j.1 : ℚ) := by linarith
          exact hij (Fin.ext (Nat.cast_injective this))
        · simp only [f, hi2, i.2, hj2, false_and, and_self, ↓reduceIte] at hfij
          have hlt := hf_lt j.1 (by omega)
          have hpos : (0 : ℚ) ≤ (i.1 : ℚ) := Nat.cast_nonneg _
          linarith
        · simp only [f, hi2, hj2, j.2, false_and, and_self, ↓reduceIte] at hfij
          have hlt := hf_lt i.1 (by omega)
          have hpos : (0 : ℚ) ≤ (j.1 : ℚ) := Nat.cast_nonneg _
          linarith
        · simp only [f, hi2, hj2, false_and, ↓reduceIte] at hfij
          have hi01 : i.1 = 0 ∨ i.1 = 1 := by omega
          have hj01 : j.1 = 0 ∨ j.1 = 1 := by omega
          rcases hi01 with hi0 | hi1 <;> rcases hj01 with hj0 | hj1
          · exact hij (Fin.ext (by omega))
          · rw [hi0, hj1] at hfij; exact hne hfij
          · rw [hi1, hj0] at hfij; exact hne hfij.symm
          · exact hij (Fin.ext (by omega))
      · intro heq01 f hf
        rw [hΘ_iff f]
        have h0 : 0 ∉ extraVars := by intro h; rw [List.mem_map] at h; obtain ⟨_, _, h⟩ := h; omega
        have h1 : 1 ∉ extraVars := by intro h; rw [List.mem_map] at h; obtain ⟨_, _, h⟩ := h; omega
        refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩,
          fun h => Nat.zero_ne_one (congrArg Fin.val h), ?_⟩
        rw [hf 0 h0, hf 1 h1, heq01]
  · -- Case 2: `Φ(0, ..., 0)` is false. Choose a tuple with minimum number `r` of distinct values
    -- where `Φ` is true, take `⋁_{π ∈ S_r}` to define `⋀_{i ≠ j} u_i ≠ u_j`, and existentially
    -- quantify `u_2, ..., u_{r-1}` to define `u_0 ≠ u_1`.
    right
    have hex_r : ∃ r : ℕ, ∃ a : Fin n → ℚ,
        (Finset.univ.image a).card = r ∧ Φ.Realize ℚ (toEnv a) := by
      let a : Fin n → ℚ := fun i => (i.1 : ℚ)
      have ha_inj : Function.Injective a := fun i j h => Fin.ext (Nat.cast_injective h)
      exact ⟨(Finset.univ.image a).card, a, rfl, hinj a ha_inj⟩
    let r := Nat.find hex_r
    obtain ⟨a₀, hcard₀, htrue₀⟩ := Nat.find_spec hex_r
    change (Finset.univ.image a₀).card = r at hcard₀
    have hmin_r : ∀ a : Fin n → ℚ, (Finset.univ.image a).card < r → ¬ Φ.Realize ℚ (toEnv a) := by
      intro a hlt ht
      exact Nat.find_min hex_r hlt ⟨a, rfl, ht⟩
    have hr_ge2 : 2 ≤ r := by
      by_contra hlt
      have hpos : 0 < r := by
        rw [← hcard₀]
        exact Finset.card_pos.mpr ⟨a₀ ⟨0, by omega⟩, Finset.mem_image.mpr ⟨⟨0, by omega⟩,
          Finset.mem_univ _, rfl⟩⟩
      have hr1 : r = 1 := by omega
      rw [hr1] at hcard₀
      obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard₀
      have ha_eq : a₀ = fun _ => c := by
        funext i
        have : a₀ i ∈ ({c} : Finset ℚ) := hc ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
        exact Finset.mem_singleton.mp this
      rw [ha_eq, hconst_inv c] at htrue₀
      exact hdiag htrue₀
    let vals : Finset ℚ := Finset.univ.image a₀
    let eVals : Fin r ≃o vals := vals.orderIsoOfFin hcard₀
    let cls : Fin n → Fin r := fun i =>
      eVals.symm ⟨a₀ i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
    have hcls_val : ∀ i : Fin n, (eVals (cls i)).1 = a₀ i := fun i => by simp [cls]
    let g₀ : ℕ → ℕ := fun k => if h : k < n then (cls ⟨k, h⟩).1 else 0
    let θ : PEFFormula L := Φ.substFree g₀
    have hθ_free : θ.freeVars ⊆ Finset.range r := by
      intro z hz
      have h1 := PEFFormula.freeVars_substFree_subset g₀ Φ hz
      rw [Finset.mem_image] at h1
      obtain ⟨w, hw, rfl⟩ := h1
      have hwn : w < n := Finset.mem_range.mp (hfree hw)
      simp [g₀, hwn]
    have hθ_noninj : ∀ ρ : ℕ → ℚ,
        (∃ i j : Fin r, i ≠ j ∧ ρ i.1 = ρ j.1) → ¬ θ.Realize ℚ ρ := by
      intro ρ ⟨i, j, hij, hρij⟩
      rw [PEFFormula.realize_substFree]
      let a' : Fin n → ℚ := fun k => ρ (cls k).1
      have heq_env : ∀ z ∈ Φ.freeVars, (ρ ∘ g₀) z = toEnv a' z := fun z hz => by
        have hzn : z < n := Finset.mem_range.mp (hfree hz)
        simp [g₀, toEnv, a', hzn]
      rw [Φ.realize_congr heq_env]
      apply hmin_r a'
      have hsub : Finset.univ.image a' ⊆ (Finset.univ.erase j).image (fun u : Fin r => ρ u.1) := by
        intro y hy
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
        by_cases hkj : cls k = j
        · exact Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩,
            by dsimp only [a']; rw [hkj, hρij]⟩
        · exact Finset.mem_image.mpr ⟨cls k, Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ _⟩, rfl⟩
      calc (Finset.univ.image a').card
          ≤ ((Finset.univ.erase j).image (fun u : Fin r => ρ u.1)).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ.erase j).card := Finset.card_image_le
        _ = r - 1 := by simp
        _ < r := by omega
    have hθ_inc : ∀ ρ : ℕ → ℚ,
        (∀ i j : Fin r, i < j → ρ i.1 < ρ j.1) → θ.Realize ℚ ρ := by
      intro ρ hinc
      rw [PEFFormula.realize_substFree]
      let a' : Fin n → ℚ := fun k => ρ (cls k).1
      have heq_env : ∀ z ∈ Φ.freeVars, (ρ ∘ g₀) z = toEnv a' z := fun z hz => by
        have hzn : z < n := Finset.mem_range.mp (hfree hz)
        simp [g₀, toEnv, a', hzn]
      rw [Φ.realize_congr heq_env]
      have hord : ∀ i j : Fin n, a₀ i < a₀ j ↔ a' i < a' j := fun i j => by
        rw [← hcls_val i, ← hcls_val j]
        have h1 : (eVals (cls i)).1 < (eVals (cls j)).1 ↔ cls i < cls j := eVals.lt_iff_lt
        rw [h1]
        constructor
        · exact hinc (cls i) (cls j)
        · intro hlt
          by_contra hnot
          rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hgt
          · dsimp only [a'] at hlt; rw [heq] at hlt; exact lt_irrefl _ hlt
          · exact lt_asymm hlt (hinc (cls j) (cls i) hgt)
      obtain ⟨σ, hσ⟩ := exists_orderIso_rat_map_tuple a₀ a' hord
      have ha'_eq : a' = σ ∘ a₀ := funext fun i => (hσ i).symm
      rw [ha'_eq, hreal_ord σ a₀]
      exact htrue₀
    let perms : List (Equiv.Perm (Fin r)) := (Finset.univ : Finset (Equiv.Perm (Fin r))).toList
    let permForm (π : Equiv.Perm (Fin r)) : PEFFormula L :=
      θ.substFree (fun k => if h : k < r then (π ⟨k, h⟩).1 else k)
    let Θ : PEFFormula L := pefBigOr θ (perms.map permForm)
    have hΘ_free : Θ.freeVars ⊆ Finset.range r := by
      intro z hz
      rw [mem_freeVars_pefBigOr] at hz
      rcases hz with h0 | ⟨ψ, hψ, hzψ⟩
      · exact hθ_free h0
      · rw [List.mem_map] at hψ
        obtain ⟨π, _, rfl⟩ := hψ
        have h1 := PEFFormula.freeVars_substFree_subset _ θ hzψ
        rw [Finset.mem_image] at h1
        obtain ⟨w, hw, rfl⟩ := h1
        have hwr : w < r := Finset.mem_range.mp (hθ_free hw)
        simp [hwr]
    have hΘ_iff : ∀ ρ : ℕ → ℚ,
        Θ.Realize ℚ ρ ↔ ∀ i j : Fin r, i ≠ j → ρ i.1 ≠ ρ j.1 := by
      intro ρ
      rw [realize_pefBigOr]
      constructor
      · intro h i j hij hρij
        rcases h with h0 | ⟨ψ, hψ, hrealψ⟩
        · exact hθ_noninj ρ ⟨i, j, hij, hρij⟩ h0
        · rw [List.mem_map] at hψ
          obtain ⟨π, _, rfl⟩ := hψ
          rw [PEFFormula.realize_substFree] at hrealψ
          exact hθ_noninj _ ⟨π.symm i, π.symm j, fun h => hij (π.symm.injective h),
            by simp [hρij]⟩ hrealψ
      · intro hdiff
        let u : Fin r → ℚ := fun i => ρ i.1
        have hu_inj : Function.Injective u := fun i j hij => by
          by_contra hne; exact hdiff i j hne hij
        let S' : Finset ℚ := Finset.univ.image u
        have hScard : S'.card = r := by
          rw [Finset.card_image_of_injective _ hu_inj, Finset.card_fin]
        let eS' : Fin r ≃o S' := S'.orderIsoOfFin hScard
        let fPerm : Fin r → Fin r := fun i =>
          Classical.choose (Finset.mem_image.mp (eS' i).2)
        have hfPerm_val : ∀ i : Fin r, u (fPerm i) = (eS' i).1 := fun i =>
          (Classical.choose_spec (Finset.mem_image.mp (eS' i).2)).2
        have hfPerm_inj : Function.Injective fPerm := fun i j hij => by
          apply eS'.injective; apply Subtype.ext; rw [← hfPerm_val i, ← hfPerm_val j, hij]
        let π : Equiv.Perm (Fin r) :=
          Equiv.ofBijective fPerm (Finite.injective_iff_bijective.mp hfPerm_inj)
        refine Or.inr ⟨permForm π,
          List.mem_map.mpr ⟨π, Finset.mem_toList.mpr (Finset.mem_univ π), rfl⟩, ?_⟩
        rw [PEFFormula.realize_substFree]
        refine hθ_inc _ fun i j hij => ?_
        simp only [Function.comp_apply, i.2, j.2, ↓reduceDIte]
        change u (fPerm i) < u (fPerm j)
        rw [hfPerm_val i, hfPerm_val j]
        exact eS'.strictMono hij
    let extraVars : List ℕ := (List.range (r - 2)).map (· + 2)
    let neF : PEFFormula L := applyPrefix (extraVars.map (.ex, ·)) Θ
    refine ⟨neF, ?_, fun ρ => ?_⟩
    · intro z hz
      rw [freeVars_applyPrefix_iff] at hz
      have hzr : z < r := Finset.mem_range.mp (hΘ_free hz.1)
      have hge : z < 2 := by
        by_contra h2
        have hmem : (QKind.ex, z) ∈ extraVars.map (QKind.ex, ·) :=
          List.mem_map.mpr
            ⟨z, List.mem_map.mpr ⟨z - 2, List.mem_range.mpr (by omega), by omega⟩, rfl⟩
        exact hz.2 (QKind.ex, z) hmem rfl
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    · have hextra_nd : extraVars.Nodup := by
        rw [List.nodup_map_iff (fun _ _ h => by omega)]
        exact List.nodup_range
      have hreal_ex : ∀ (vs : List ℕ) (φ : PEFFormula L) (ρ : ℕ → ℚ),
          vs.Nodup →
          ((applyPrefix (vs.map (.ex, ·)) φ).Realize ℚ ρ ↔
            ∃ f : ℕ → ℚ, (∀ z, z ∉ vs → f z = ρ z) ∧ φ.Realize ℚ f) := by
        intro vs
        induction vs with
        | nil =>
          intro φ ρ _
          simp only [List.map_nil, applyPrefix_nil, List.not_mem_nil, not_false_eq_true,
            forall_true_left]
          exact ⟨fun h => ⟨ρ, fun _ => rfl, h⟩, fun ⟨f, hf, h⟩ => by
            have : f = ρ := funext hf; rwa [← this]⟩
        | cons v vs ih =>
          intro φ ρ hnd
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, applyPrefix_cons_ex, PEFFormula.realize_ex]
          constructor
          · rintro ⟨a, ha⟩
            obtain ⟨f, hf, hφ⟩ := (ih φ _ hnd.2).mp ha
            refine ⟨f, fun z hz => ?_, hφ⟩
            rw [List.mem_cons, not_or] at hz
            rw [hf z hz.2, Function.update_of_ne hz.1]
          · rintro ⟨f, hf, hφ⟩
            refine ⟨f v, (ih φ _ hnd.2).mpr ⟨f, fun z hz => ?_, hφ⟩⟩
            by_cases hzv : z = v
            · subst hzv; simp
            · rw [Function.update_of_ne hzv, hf z (by simp [hzv, hz])]
      rw [hreal_ex extraVars Θ ρ hextra_nd]
      constructor
      · rintro ⟨f, hf, hΘf⟩
        have h0 : 0 ∉ extraVars := by intro h; rw [List.mem_map] at h; obtain ⟨_, _, h⟩ := h; omega
        have h1 : 1 ∉ extraVars := by intro h; rw [List.mem_map] at h; obtain ⟨_, _, h⟩ := h; omega
        have hdiff := (hΘ_iff f).mp hΘf ⟨0, by omega⟩ ⟨1, by omega⟩
          (fun h => Nat.zero_ne_one (congrArg Fin.val h))
        rwa [hf 0 h0, hf 1 h1] at hdiff
      · intro hne
        let M : ℚ := max (|ρ 0|) (|ρ 1|) + 1
        let f : ℕ → ℚ := fun z => if 2 ≤ z ∧ z < r then M + (z : ℚ) else ρ z
        refine ⟨f, fun z hz => ?_, (hΘ_iff f).mpr fun i j hij hfij => ?_⟩
        · have hnot : ¬ (2 ≤ z ∧ z < r) := by
            rintro ⟨h1, h2⟩
            exact hz (List.mem_map.mpr ⟨z - 2, List.mem_range.mpr (by omega), by omega⟩)
          simp [f, hnot]
        · have hf_lt : ∀ k : ℕ, k < 2 → ρ k < M := fun k hk => by
            have hle0 : ρ 0 ≤ |ρ 0| := le_abs_self _
            have hle1 : ρ 1 ≤ |ρ 1| := le_abs_self _
            have : k = 0 ∨ k = 1 := by omega
            rcases this with rfl | rfl
            · linarith [le_max_left |ρ 0| |ρ 1|]
            · linarith [le_max_right |ρ 0| |ρ 1|]
          by_cases hi2 : 2 ≤ i.1 <;> by_cases hj2 : 2 ≤ j.1
          · simp only [f, hi2, i.2, hj2, j.2, and_self, ↓reduceIte] at hfij
            have : (i.1 : ℚ) = (j.1 : ℚ) := by linarith
            exact hij (Fin.ext (Nat.cast_injective this))
          · simp only [f, hi2, i.2, hj2, false_and, and_self, ↓reduceIte] at hfij
            have hlt := hf_lt j.1 (by omega)
            have hpos : (0 : ℚ) ≤ (i.1 : ℚ) := Nat.cast_nonneg _
            linarith
          · simp only [f, hi2, hj2, j.2, false_and, and_self, ↓reduceIte] at hfij
            have hlt := hf_lt i.1 (by omega)
            have hpos : (0 : ℚ) ≤ (j.1 : ℚ) := Nat.cast_nonneg _
            linarith
          · simp only [f, hi2, hj2, false_and, ↓reduceIte] at hfij
            have hi01 : i.1 = 0 ∨ i.1 = 1 := by omega
            have hj01 : j.1 = 0 ∨ j.1 = 1 := by omega
            rcases hi01 with hi0 | hi1 <;> rcases hj01 with hj0 | hj1
            · exact hij (Fin.ext (by omega))
            · rw [hi0, hj1] at hfij; exact hne hfij
            · rw [hi1, hj0] at hfij; exact hne hfij.symm
            · exact hij (Fin.ext (by omega))

end SharedPEFTools

end Papers.arxiv_2408_13840
