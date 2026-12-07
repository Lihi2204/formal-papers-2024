module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Jun Yan, "Descents and
   inversions in powers of permutations", arXiv:2408.01211, https://arxiv.org/abs/2408.01211.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01211.GrassmannianRootsComposeList
public import Papers.arxiv_2408_01211.GrassmannianRootsUnique
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.GroupTheory.Perm.Cycle.Factors
import TauCeti.GroupTheory.Perm.PermCongr
import TauCeti.GroupTheory.Perm.SumCongr

/-!
# Grassmannian $k$-th roots of the identity permutation

This file formalizes Theorem 1.4 (`\label{thr:Grassmanianqthpower}`, lines 99–106 and 531–538) of
Stijn Cambie and Jun Yan, *"Descents and inversions in powers of permutations"*
(`arXiv:2408.01211v2`).

For every $k \ge 2$ and $n \ge 0$, the number of Grassmannian permutations $\pi \in \mathfrak{S}_n$
with $\pi(1) \neq 1$, $\pi(n) \neq n$, and $\pi^k = \mathrm{id}$ equals the number of non-negative
integer solutions to
$$\sum_{d \in \mathcal{D}_k} d \cdot \sum_{i = 1}^{N_d} x_{d, i} = n,$$
where $\mathcal{D}_k$ is the set of divisors of $k$ excluding $1$ and $N_d$ is the number of
Grassmannian $d$-cycles (`Equiv.Perm.grassmannianCycleCount d`). When $p$ is prime,
$N_p = (2^p - 2) / p$ and the count specializes to $\binom{n / p + N_p - 1}{N_p - 1}$ if
$p \mid n$, and $0$ otherwise.
## Main declarations

* `Papers.«arxiv-2408.01211».rootToSol_injective`: injectivity of the cycle-decomposition map
  `rootToSol`.
* `Papers.«arxiv-2408.01211».grassmannianRootEquivSol`: canonical equivalence between Grassmannian
  $k$-th roots of the identity in $\mathfrak{S}_n$ with $\pi(0) \neq 0, \pi(n - 1) \neq n - 1$ and
  non-negative integer solutions to $\sum_{d \in \mathcal{D}_k} d \sum_{i = 1}^{N_d} x_{d, i} = n$.
* `Papers.«arxiv-2408.01211».card_grassmannianRoot_eq_card_solutions`: Theorem 1.4
  (`\label{thr:Grassmanianqthpower}`), equating the count of Grassmannian $k$-th roots of the
  identity without fixed endpoints to the solution count.
* `Papers.«arxiv-2408.01211».card_grassmannianRoot_prime`: prime specialization of Theorem 1.4,
  giving $\binom{n / p + N_p - 1}{N_p - 1}$ when $p \mid n$ and $0$ otherwise.

## Source correspondence

- `main.tex` (`arXiv:2408.01211v2`):
  - Theorem 1.4 (`\label{thr:Grassmanianqthpower}`, lines 99–106 and 531–538):
    `rootToSol_injective`, `grassmannianRootEquivSol`, `card_grassmannianRoot_eq_card_solutions`,
    `card_grassmannianRoot_prime`.
-/

public section

namespace Papers.arxiv_2408_01211

open Equiv

/-! ### Injectivity of `rootToSol` via Lemma `lem:determined_order` -/

private def finOrderIsoCongr {m n : ℕ} (h : m = n) : Fin m ≃o Fin n :=
  OrderIso.ofRelIsoLT { toEquiv := finCongr h, map_rel_iff' := Iff.rfl }

private lemma strictMono_equiv_fin_eq_refl {n : ℕ} (ψ : Fin n ≃ Fin n)
    (hψ : StrictMono ψ) : ψ = Equiv.refl (Fin n) := by
  have hle : ∀ x : Fin n, (x : ℕ) ≤ (ψ x : ℕ) := by
    rcases n with _ | m
    · intro x; exact Fin.elim0 x
    · intro x
      refine Fin.induction (Nat.zero_le _) (fun k ih ↦ ?_) x
      have hlt : (k.castSucc : ℕ) < (ψ k.succ : ℕ) :=
        lt_of_le_of_lt ih (Fin.lt_def.mp (hψ Fin.castSucc_lt_succ))
      exact Nat.succ_le_of_lt hlt
  have hsum : ∑ x : Fin n, (x : ℕ) = ∑ x : Fin n, (ψ x : ℕ) :=
    (Equiv.sum_comp ψ Fin.val).symm
  have heq : ∀ x ∈ (Finset.univ : Finset (Fin n)), (x : ℕ) = (ψ x : ℕ) :=
    (Finset.sum_eq_sum_iff_of_le fun x _ ↦ hle x).mp hsum
  ext x
  exact (heq x (Finset.mem_univ x)).symm

private lemma descentCount_finCongr_permCongr {m n : ℕ} (h : m = n) (σ : Perm (Fin m)) :
    ((finCongr h).permCongr σ).descentCount = σ.descentCount := by
  subst h
  have : (finCongr rfl : Fin m ≃ Fin m) = Equiv.refl _ := by ext x; rfl
  rw [this]
  rfl

lemma rootToSol_injective {n k : ℕ} (hk : 0 < k) : Function.Injective (@rootToSol n k hk) := by
  rcases n with _ | m
  · intro π₁ π₂ _
    ext x; exact Fin.elim0 x
  intro π₁ π₂ hsol
  have hfun : ∀ p : GrassmannianRootIndex k,
      rootToSolFun hk π₁.2 p = rootToSolFun hk π₂.2 p :=
    fun p ↦ congrArg (fun s : grassmannianRootSolFinset (m + 1) k ↦ s.1 p) hsol
  let fiber₁ (p : GrassmannianRootIndex k) : Finset (Perm (Fin (m + 1))) :=
    π₁.1.cycleFactorsFinset.filter fun c ↦
      ∃ hc : c ∈ π₁.1.cycleFactorsFinset, cycleIndex hk π₁.2 hc = p
  let fiber₂ (p : GrassmannianRootIndex k) : Finset (Perm (Fin (m + 1))) :=
    π₂.1.cycleFactorsFinset.filter fun c ↦
      ∃ hc : c ∈ π₂.1.cycleFactorsFinset, cycleIndex hk π₂.2 hc = p
  have hcard_fiber : ∀ p : GrassmannianRootIndex k, (fiber₁ p).card = (fiber₂ p).card := by
    intro p
    have hc₁ : (fiber₁ p).card = rootToSolFun hk π₁.2 p := by
      rw [rootToSolFun_def]
      refine Finset.card_bij (fun c hc ↦ ⟨c, (Finset.mem_filter.mp hc).1⟩)
        (fun c hc ↦ ?_) (fun c₁ _ c₂ _ h ↦ congrArg Subtype.val h) (fun c hc ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_attach, true_and]
        obtain ⟨_, hp⟩ := (Finset.mem_filter.mp hc).2
        exact hp
      · simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hc
        exact ⟨c.1, Finset.mem_filter.mpr ⟨c.2, c.2, hc⟩, Subtype.ext rfl⟩
    have hc₂ : (fiber₂ p).card = rootToSolFun hk π₂.2 p := by
      rw [rootToSolFun_def]
      refine Finset.card_bij (fun c hc ↦ ⟨c, (Finset.mem_filter.mp hc).1⟩)
        (fun c hc ↦ ?_) (fun c₁ _ c₂ _ h ↦ congrArg Subtype.val h) (fun c hc ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_attach, true_and]
        obtain ⟨_, hp⟩ := (Finset.mem_filter.mp hc).2
        exact hp
      · simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hc
        exact ⟨c.1, Finset.mem_filter.mpr ⟨c.2, c.2, hc⟩, Subtype.ext rfl⟩
    rw [hc₁, hc₂, hfun p]
  let minElt (c : Perm (Fin (m + 1))) : Fin (m + 1) :=
    if h : c.support.Nonempty then c.support.min' h else ⟨0, Nat.succ_pos m⟩
  have hmin_spec : ∀ {π : Perm (Fin (m + 1))} {c : Perm (Fin (m + 1))}
      (hc : c ∈ π.cycleFactorsFinset),
      minElt c = c.support.min' (Perm.mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support := by
    intro π c hc
    have hne := (Perm.mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
    simp [minElt, hne]
  have hmin_inj₁ : ∀ p : GrassmannianRootIndex k,
      Set.InjOn minElt (fiber₁ p : Set (Perm (Fin (m + 1)))) := by
    intro p c₁ hc₁ c₂ hc₂ heq
    have hc₁' : c₁ ∈ π₁.1.cycleFactorsFinset := (Finset.mem_filter.mp hc₁).1
    have hc₂' : c₂ ∈ π₁.1.cycleFactorsFinset := (Finset.mem_filter.mp hc₂).1
    rw [hmin_spec hc₁', hmin_spec hc₂'] at heq
    have hmem₁ := Finset.min'_mem c₁.support
      (Perm.mem_cycleFactorsFinset_iff.mp hc₁').1.nonempty_support
    have hmem₂ := Finset.min'_mem c₂.support
      (Perm.mem_cycleFactorsFinset_iff.mp hc₂').1.nonempty_support
    rw [← heq] at hmem₂
    have hcyc₁ : c₁ = π₁.1.cycleOf _ := Perm.cycle_is_cycleOf hmem₁ hc₁'
    have hcyc₂ : c₂ = π₁.1.cycleOf _ := Perm.cycle_is_cycleOf hmem₂ hc₂'
    exact hcyc₁.trans hcyc₂.symm
  have hmin_inj₂ : ∀ p : GrassmannianRootIndex k,
      Set.InjOn minElt (fiber₂ p : Set (Perm (Fin (m + 1)))) := by
    intro p c₁ hc₁ c₂ hc₂ heq
    have hc₁' : c₁ ∈ π₂.1.cycleFactorsFinset := (Finset.mem_filter.mp hc₁).1
    have hc₂' : c₂ ∈ π₂.1.cycleFactorsFinset := (Finset.mem_filter.mp hc₂).1
    rw [hmin_spec hc₁', hmin_spec hc₂'] at heq
    have hmem₁ := Finset.min'_mem c₁.support
      (Perm.mem_cycleFactorsFinset_iff.mp hc₁').1.nonempty_support
    have hmem₂ := Finset.min'_mem c₂.support
      (Perm.mem_cycleFactorsFinset_iff.mp hc₂').1.nonempty_support
    rw [← heq] at hmem₂
    have hcyc₁ : c₁ = π₂.1.cycleOf _ := Perm.cycle_is_cycleOf hmem₁ hc₁'
    have hcyc₂ : c₂ = π₂.1.cycleOf _ := Perm.cycle_is_cycleOf hmem₂ hc₂'
    exact hcyc₁.trans hcyc₂.symm
  let fiberEquiv (p : GrassmannianRootIndex k) : fiber₁ p ≃ fiber₂ p :=
    let s₁ := (fiber₁ p).image minElt
    let s₂ := (fiber₂ p).image minElt
    have hcard_s : s₁.card = s₂.card := by
      rw [Finset.card_image_of_injOn (hmin_inj₁ p),
        Finset.card_image_of_injOn (hmin_inj₂ p), hcard_fiber p]
    let e₁ : fiber₁ p ≃ s₁ :=
      { toFun := fun c ↦ ⟨minElt c.1, Finset.mem_image_of_mem _ c.2⟩
        invFun := fun y ↦
          have hy := Finset.mem_image.mp y.2
          ⟨Classical.choose hy, (Classical.choose_spec hy).1⟩
        left_inv := fun c ↦ by
          apply Subtype.ext
          have hy := Finset.mem_image.mp (Finset.mem_image_of_mem minElt c.2)
          exact hmin_inj₁ p (Classical.choose_spec hy).1 c.2 (Classical.choose_spec hy).2
        right_inv := fun y ↦ by
          apply Subtype.ext
          exact (Classical.choose_spec (Finset.mem_image.mp y.2)).2 }
    let e₂ : fiber₂ p ≃ s₂ :=
      { toFun := fun c ↦ ⟨minElt c.1, Finset.mem_image_of_mem _ c.2⟩
        invFun := fun y ↦
          have hy := Finset.mem_image.mp y.2
          ⟨Classical.choose hy, (Classical.choose_spec hy).1⟩
        left_inv := fun c ↦ by
          apply Subtype.ext
          have hy := Finset.mem_image.mp (Finset.mem_image_of_mem minElt c.2)
          exact hmin_inj₂ p (Classical.choose_spec hy).1 c.2 (Classical.choose_spec hy).2
        right_inv := fun y ↦ by
          apply Subtype.ext
          exact (Classical.choose_spec (Finset.mem_image.mp y.2)).2 }
    e₁.trans (((s₁.orderIsoOfFin rfl).symm.trans (finOrderIsoCongr hcard_s)).trans
      (s₂.orderIsoOfFin rfl)).toEquiv |>.trans e₂.symm
  have hfiberEquiv_mono : ∀ (p : GrassmannianRootIndex k) (c₁ c₂ : fiber₁ p),
      minElt c₁.1 < minElt c₂.1 ↔ minElt (fiberEquiv p c₁).1 < minElt (fiberEquiv p c₂).1 := by
    intro p c₁ c₂
    let s₁ := (fiber₁ p).image minElt
    let s₂ := (fiber₂ p).image minElt
    have hcard_s : s₁.card = s₂.card := by
      rw [Finset.card_image_of_injOn (hmin_inj₁ p),
        Finset.card_image_of_injOn (hmin_inj₂ p), hcard_fiber p]
    let y₁ : s₁ := ⟨minElt c₁.1, Finset.mem_image_of_mem _ c₁.2⟩
    let y₂ : s₁ := ⟨minElt c₂.1, Finset.mem_image_of_mem _ c₂.2⟩
    let z₁ : s₂ := (s₂.orderIsoOfFin rfl)
      ((finOrderIsoCongr hcard_s) ((s₁.orderIsoOfFin rfl).symm y₁))
    let z₂ : s₂ := (s₂.orderIsoOfFin rfl)
      ((finOrderIsoCongr hcard_s) ((s₁.orderIsoOfFin rfl).symm y₂))
    have hz₁_eq : minElt (fiberEquiv p c₁).1 = z₁.1 :=
      (Classical.choose_spec (Finset.mem_image.mp z₁.2)).2
    have hz₂_eq : minElt (fiberEquiv p c₂).1 = z₂.1 :=
      (Classical.choose_spec (Finset.mem_image.mp z₂.2)).2
    rw [hz₁_eq, hz₂_eq]
    have hy_lt : y₁ < y₂ ↔ minElt c₁.1 < minElt c₂.1 := Subtype.mk_lt_mk
    have hz_lt : z₁ < z₂ ↔ y₁ < y₂ := by
      simp only [z₁, z₂, OrderIso.lt_iff_lt]
    exact hy_lt.symm.trans hz_lt.symm
  let tag₁ (c : π₁.1.cycleFactorsFinset) : (p : GrassmannianRootIndex k) × fiber₁ p :=
    let p := cycleIndex hk π₁.2 c.2
    ⟨p, ⟨c.1, Finset.mem_filter.mpr ⟨c.2, c.2, rfl⟩⟩⟩
  let tag₂ (c : π₂.1.cycleFactorsFinset) : (p : GrassmannianRootIndex k) × fiber₂ p :=
    let p := cycleIndex hk π₂.2 c.2
    ⟨p, ⟨c.1, Finset.mem_filter.mpr ⟨c.2, c.2, rfl⟩⟩⟩
  let eTag₁ : π₁.1.cycleFactorsFinset ≃ (p : GrassmannianRootIndex k) × fiber₁ p :=
    { toFun := tag₁
      invFun := fun q ↦ ⟨q.2.1, (Finset.mem_filter.mp q.2.2).1⟩
      left_inv := fun c ↦ by ext; rfl
      right_inv := fun q ↦ by
        rcases q with ⟨p, ⟨c, hc⟩⟩
        obtain ⟨_, _, hp⟩ := Finset.mem_filter.mp hc
        subst hp
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext rfl)) }
  let eTag₂ : π₂.1.cycleFactorsFinset ≃ (p : GrassmannianRootIndex k) × fiber₂ p :=
    { toFun := tag₂
      invFun := fun q ↦ ⟨q.2.1, (Finset.mem_filter.mp q.2.2).1⟩
      left_inv := fun c ↦ by ext; rfl
      right_inv := fun q ↦ by
        rcases q with ⟨p, ⟨c, hc⟩⟩
        obtain ⟨_, _, hp⟩ := Finset.mem_filter.mp hc
        subst hp
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext rfl)) }
  let φ : π₁.1.cycleFactorsFinset ≃ π₂.1.cycleFactorsFinset :=
    eTag₁.trans ((Equiv.sigmaCongrRight fiberEquiv).trans eTag₂.symm)
  have hφ_idx : ∀ c : π₁.1.cycleFactorsFinset,
      cycleIndex hk π₂.2 (φ c).2 = cycleIndex hk π₁.2 c.2 := by
    intro c
    let p := cycleIndex hk π₁.2 c.2
    have hmem : (φ c).1 ∈ fiber₂ p := (fiberEquiv p ⟨c.1, Finset.mem_filter.mpr ⟨c.2, c.2, rfl⟩⟩).2
    exact (Finset.mem_filter.mp hmem).2.2
  have hφ_card : ∀ c : π₁.1.cycleFactorsFinset, (φ c).1.support.card = c.1.support.card := by
    intro c
    exact congrArg (fun p : GrassmannianRootIndex k ↦ p.1.1) (hφ_idx c)
  have hφ_same_mono : ∀ (c₁ c₂ : π₁.1.cycleFactorsFinset),
      cycleIndex hk π₁.2 c₁.2 = cycleIndex hk π₁.2 c₂.2 →
      (minElt c₁.1 < minElt c₂.1 ↔ minElt (φ c₁).1 < minElt (φ c₂).1) := by
    intro c₁ c₂ hp
    let p := cycleIndex hk π₁.2 c₁.2
    let f₁ : fiber₁ p := ⟨c₁.1, Finset.mem_filter.mpr ⟨c₁.2, c₁.2, rfl⟩⟩
    let f₂ : fiber₁ p := ⟨c₂.1, Finset.mem_filter.mpr ⟨c₂.2, c₂.2, hp.symm⟩⟩
    have h1 : (φ c₁).1 = (fiberEquiv p f₁).1 := rfl
    have h2 : (φ c₂).1 = (fiberEquiv p f₂).1 := by
      have heq : (⟨cycleIndex hk π₁.2 c₂.2,
          ⟨c₂.1, Finset.mem_filter.mpr ⟨c₂.2, c₂.2, rfl⟩⟩⟩ :
          (q : GrassmannianRootIndex k) × fiber₁ q) = ⟨p, f₂⟩ := by
        have haux : ∀ (q : GrassmannianRootIndex k) (hq : cycleIndex hk π₁.2 c₂.2 = q)
            (hqp : q = p),
            (⟨q, ⟨c₂.1, Finset.mem_filter.mpr ⟨c₂.2, c₂.2, hq⟩⟩⟩ :
              (r : GrassmannianRootIndex k) × fiber₁ r) = ⟨p, f₂⟩ := by
          rintro q hq rfl
          rfl
        exact haux (cycleIndex hk π₁.2 c₂.2) rfl hp.symm
      change (eTag₂.symm (Equiv.sigmaCongrRight fiberEquiv
        ⟨cycleIndex hk π₁.2 c₂.2, ⟨c₂.1, Finset.mem_filter.mpr ⟨c₂.2, c₂.2, rfl⟩⟩⟩)).1 = _
      rw [heq]
      rfl
    rw [h1, h2]
    exact hfiberEquiv_mono p f₁ f₂
  -- Assemble point-level bijection `ψ : Fin (m + 1) ≃ Fin (m + 1)` sending each `c.support`
  -- order-isomorphically to `(φ c).support`
  let mapCycle (c : π₁.1.cycleFactorsFinset) : c.1.support ≃o (φ c).1.support :=
    (c.1.support.orderIsoOfFin rfl).symm.trans
      ((finOrderIsoCongr (hφ_card c).symm).trans ((φ c).1.support.orderIsoOfFin rfl))
  have hcover₁ : ∀ x : Fin (m + 1), ∃! c : π₁.1.cycleFactorsFinset, x ∈ c.1.support := by
    intro x
    have hx : x ∈ π₁.1.support :=
      Perm.mem_support.mpr (no_fixedPoints_of_mem_grassmannianRootFinset π₁.2 x)
    let c₀ := π₁.1.cycleOf x
    have hc₀ : c₀ ∈ π₁.1.cycleFactorsFinset := Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hx
    refine ⟨⟨c₀, hc₀⟩,
      (Perm.mem_support_cycleOf_iff' (no_fixedPoints_of_mem_grassmannianRootFinset π₁.2 x)).mpr
        (Perm.SameCycle.refl π₁.1 x), ?_⟩
    rintro ⟨c, hc⟩ hxc
    exact Subtype.ext (Perm.cycle_is_cycleOf hxc hc)
  have hcover₂ : ∀ y : Fin (m + 1), ∃! d : π₂.1.cycleFactorsFinset, y ∈ d.1.support := by
    intro y
    have hy : y ∈ π₂.1.support :=
      Perm.mem_support.mpr (no_fixedPoints_of_mem_grassmannianRootFinset π₂.2 y)
    let d₀ := π₂.1.cycleOf y
    have hd₀ : d₀ ∈ π₂.1.cycleFactorsFinset := Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hy
    refine ⟨⟨d₀, hd₀⟩,
      (Perm.mem_support_cycleOf_iff' (no_fixedPoints_of_mem_grassmannianRootFinset π₂.2 y)).mpr
        (Perm.SameCycle.refl π₂.1 y), ?_⟩
    rintro ⟨d, hd⟩ hyd
    exact Subtype.ext (Perm.cycle_is_cycleOf hyd hd)
  let ψ : Fin (m + 1) ≃ Fin (m + 1) :=
    { toFun := fun x ↦
        let c := Classical.choose (hcover₁ x)
        (mapCycle c ⟨x, (Classical.choose_spec (hcover₁ x)).1⟩).1
      invFun := fun y ↦
        let d := Classical.choose (hcover₂ y)
        ((mapCycle (φ.symm d)).symm ⟨y, by
          have hy : y ∈ (φ (φ.symm d)).1.support := by
            rw [φ.apply_symm_apply]
            exact (Classical.choose_spec (hcover₂ y)).1
          exact hy⟩).1
      left_inv := fun x ↦ by
        let c := Classical.choose (hcover₁ x)
        have hc : x ∈ c.1.support := (Classical.choose_spec (hcover₁ x)).1
        let y : Fin (m + 1) := (mapCycle c ⟨x, hc⟩).1
        have hy : y ∈ (φ c).1.support := (mapCycle c ⟨x, hc⟩).2
        have hd_eq : Classical.choose (hcover₂ y) = φ c :=
          (hcover₂ y).unique (Classical.choose_spec (hcover₂ y)).1 hy
        have hpt : ∀ (d' : π₂.1.cycleFactorsFinset) (hd' : y ∈ (φ (φ.symm d')).1.support),
            d' = φ c →
              ((mapCycle (φ.symm d')).symm ⟨y, hd'⟩).1 = ((mapCycle c).symm ⟨y, hy⟩).1 := by
          rintro d' hd' rfl
          have hcc : ∀ (c' : π₁.1.cycleFactorsFinset) (hc' : y ∈ (φ c').1.support),
              c' = c → ((mapCycle c').symm ⟨y, hc'⟩).1 = ((mapCycle c).symm ⟨y, hy⟩).1 := by
            rintro c' hc' rfl; rfl
          exact hcc (φ.symm (φ c)) hd' (φ.symm_apply_apply c)
        exact (hpt (Classical.choose (hcover₂ y)) _ hd_eq).trans (by simp [y])
      right_inv := fun y ↦ by
        let d := Classical.choose (hcover₂ y)
        have hd : y ∈ d.1.support := (Classical.choose_spec (hcover₂ y)).1
        let c := φ.symm d
        have hd' : y ∈ (φ c).1.support := by
          have h := hd; rw [← φ.apply_symm_apply d] at h; exact h
        let x : Fin (m + 1) := ((mapCycle c).symm ⟨y, hd'⟩).1
        have hx : x ∈ c.1.support := ((mapCycle c).symm ⟨y, hd'⟩).2
        have hc_eq : Classical.choose (hcover₁ x) = c :=
          (hcover₁ x).unique (Classical.choose_spec (hcover₁ x)).1 hx
        have hpt : ∀ (c' : π₁.1.cycleFactorsFinset) (hc' : x ∈ c'.1.support),
            c' = c → (mapCycle c' ⟨x, hc'⟩).1 = (mapCycle c ⟨x, hx⟩).1 := by
          rintro c' hc' rfl; rfl
        exact (hpt (Classical.choose (hcover₁ x)) _ hc_eq).trans (by simp [x]) }
  have hψ_on_cycle : ∀ (c : π₁.1.cycleFactorsFinset) (x : Fin (m + 1)) (hx : x ∈ c.1.support),
      ψ x = (mapCycle c ⟨x, hx⟩).1 := by
    intro c x hx
    have hc_eq : Classical.choose (hcover₁ x) = c :=
      (hcover₁ x).unique (Classical.choose_spec (hcover₁ x)).1 hx
    have hpt : ∀ (c' : π₁.1.cycleFactorsFinset) (hc' : x ∈ c'.1.support),
        c' = c → (mapCycle c' ⟨x, hc'⟩).1 = (mapCycle c ⟨x, hx⟩).1 := by
      rintro c' hc' rfl; rfl
    exact hpt (Classical.choose (hcover₁ x)) _ hc_eq
  have hψ_conj : ∀ x : Fin (m + 1), π₂.1 (ψ x) = ψ (π₁.1 x) := by
    intro x
    let c := Classical.choose (hcover₁ x)
    have hx : x ∈ c.1.support := (Classical.choose_spec (hcover₁ x)).1
    have hπx : π₁.1 x ∈ c.1.support := by
      rw [← (Perm.mem_cycleFactorsFinset_iff.mp c.2).2 x hx]
      exact Perm.apply_mem_support.mpr hx
    rw [hψ_on_cycle c x hx, hψ_on_cycle c (π₁.1 x) hπx]
    let p := cycleIndex hk π₁.2 c.2
    have hS₁ : ∀ u ∈ c.1.support, π₁.1 u ∈ c.1.support := fun u hu ↦ by
      rw [← (Perm.mem_cycleFactorsFinset_iff.mp c.2).2 u hu]
      exact Perm.apply_mem_support.mpr hu
    have hS₂ : ∀ v ∈ (φ c).1.support, π₂.1 v ∈ (φ c).1.support := fun v hv ↦ by
      rw [← (Perm.mem_cycleFactorsFinset_iff.mp (φ c).2).2 v hv]
      exact Perm.apply_mem_support.mpr hv
    have hr₁ := restrictPerm_eq_cycleOfIndex hk π₁.2 c.2
    have hr₂ := restrictPerm_eq_cycleOfIndex hk π₂.2 (φ c).2
    let i : Fin c.1.support.card := (c.1.support.orderIsoOfFin rfl).symm ⟨x, hx⟩
    have hx_eq : (c.1.support.orderIsoOfFin rfl i).1 = x := by simp [i]
    have hidx_c : cycleIndex hk π₂.2 (φ c).2 = p := hφ_idx c
    have hcard_c : (φ c).1.support.card = c.1.support.card := hφ_card c
    let j : Fin (φ c).1.support.card := finCongr hcard_c.symm i
    have hmap_x : (mapCycle c ⟨x, hx⟩).1 = ((φ c).1.support.orderIsoOfFin rfl j).1 := rfl
    rw [hmap_x, ← orderIsoOfFin_restrictPerm π₂.1 (φ c).1.support hS₂ j, hr₂]
    have hmap_πx : (mapCycle c ⟨π₁.1 x, hπx⟩).1 =
        ((φ c).1.support.orderIsoOfFin rfl
          (finCongr hcard_c.symm (restrictPerm π₁.1 c.1.support hS₁ i))).1 := by
      have hπi : (c.1.support.orderIsoOfFin rfl (restrictPerm π₁.1 c.1.support hS₁ i)).1 =
          π₁.1 x := by
        rw [orderIsoOfFin_restrictPerm, hx_eq]
      have hsub : (⟨π₁.1 x, hπx⟩ : c.1.support) =
          c.1.support.orderIsoOfFin rfl (restrictPerm π₁.1 c.1.support hS₁ i) :=
        Subtype.ext hπi.symm
      rw [hsub]
      simp only [mapCycle, OrderIso.trans_apply, OrderIso.symm_apply_apply]
      rfl
    rw [hmap_πx, hr₁]
    have h1 : ∀ (q : GrassmannianRootIndex k) (hq : q = p)
        (hc : (φ c).1.support.card = q.1.1) (hc' : q.1.1 = c.1.support.card),
        ((φ c).1.support.orderIsoOfFin hc
          (cycleOfIndex q (finCongr hc'.symm i))).1 =
        ((φ c).1.support.orderIsoOfFin hc
          (finCongr hc'.symm (cycleOfIndex p i))).1 := by
      rintro q rfl hc hc'
      rfl
    exact h1 (cycleIndex hk π₂.2 (φ c).2) hidx_c rfl hcard_c
  have hψ_mono : StrictMono ψ := by
    intro u v huv
    let c := Classical.choose (hcover₁ u)
    let c' := Classical.choose (hcover₁ v)
    have hu : u ∈ c.1.support := (Classical.choose_spec (hcover₁ u)).1
    have hv : v ∈ c'.1.support := (Classical.choose_spec (hcover₁ v)).1
    by_cases hcc' : c = c'
    · have hv' : v ∈ c.1.support := hcc' ▸ hv
      rw [hψ_on_cycle c u hu, hψ_on_cycle c v hv']
      exact Subtype.coe_lt_coe.mpr ((mapCycle c).lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr huv))
    · have hdisj₁ : Disjoint c.1.support c'.1.support :=
        cycleFactorsFinset_pairwiseDisjoint_support π₁.1 c.2 c'.2 (fun h ↦ hcc' (Subtype.ext h))
      have hφ_ne : φ c ≠ φ c' := fun h ↦ hcc' (φ.injective h)
      have hdisj₂ : Disjoint (φ c).1.support (φ c').1.support :=
        cycleFactorsFinset_pairwiseDisjoint_support π₂.1 (φ c).2 (φ c').2
          (fun h ↦ hφ_ne (Subtype.ext h))
      let S₁ : Finset (Fin (m + 1)) := c.1.support ∪ c'.1.support
      let S₂ : Finset (Fin (m + 1)) := (φ c).1.support ∪ (φ c').1.support
      let r := c.1.support.card
      let s := c'.1.support.card
      have hS₁_card : S₁.card = r + s := Finset.card_union_of_disjoint hdisj₁
      have hS₂_card : S₂.card = r + s := by
        rw [Finset.card_union_of_disjoint hdisj₂, hφ_card c, hφ_card c']
      let ιS₁ : Fin (r + s) ≃o S₁ := S₁.orderIsoOfFin hS₁_card
      let ιS₂ : Fin (r + s) ≃o S₂ := S₂.orderIsoOfFin hS₂_card
      let ιc₁ : Fin r ≃o c.1.support := c.1.support.orderIsoOfFin rfl
      let ιc'₁ : Fin s ≃o c'.1.support := c'.1.support.orderIsoOfFin rfl
      let ιc₂ : Fin r ≃o (φ c).1.support :=
        (finOrderIsoCongr (hφ_card c).symm).trans ((φ c).1.support.orderIsoOfFin rfl)
      let ιc'₂ : Fin s ≃o (φ c').1.support :=
        (finOrderIsoCongr (hφ_card c').symm).trans ((φ c').1.support.orderIsoOfFin rfl)
      let e₁ : Fin r ⊕ Fin s ≃ Fin (r + s) :=
        { toFun := Sum.elim
            (fun i ↦ ιS₁.symm ⟨(ιc₁ i).1, Finset.mem_union_left _ (ιc₁ i).2⟩)
            (fun j ↦ ιS₁.symm ⟨(ιc'₁ j).1, Finset.mem_union_right _ (ιc'₁ j).2⟩)
          invFun := fun z ↦
            if hz : (ιS₁ z).1 ∈ c.1.support then
              Sum.inl (ιc₁.symm ⟨(ιS₁ z).1, hz⟩)
            else
              Sum.inr (ιc'₁.symm ⟨(ιS₁ z).1,
                (Finset.mem_union.mp (ιS₁ z).2).resolve_left hz⟩)
          left_inv := fun x ↦ by
            dsimp only
            rcases x with i | j
            · have hmem : (ιc₁ i).1 ∈ c.1.support := (ιc₁ i).2
              simp [hmem]
            · have hnot : (ιc'₁ j).1 ∉ c.1.support :=
                Finset.disjoint_right.mp hdisj₁ (ιc'₁ j).2
              simp [hnot]
          right_inv := fun z ↦ by
            dsimp only
            split_ifs with hz
            · apply ιS₁.injective; ext; simp
            · apply ιS₁.injective; ext; simp }
      let e₂ : Fin r ⊕ Fin s ≃ Fin (r + s) :=
        { toFun := Sum.elim
            (fun i ↦ ιS₂.symm ⟨(ιc₂ i).1, Finset.mem_union_left _ (ιc₂ i).2⟩)
            (fun j ↦ ιS₂.symm ⟨(ιc'₂ j).1, Finset.mem_union_right _ (ιc'₂ j).2⟩)
          invFun := fun z ↦
            if hz : (ιS₂ z).1 ∈ (φ c).1.support then
              Sum.inl (ιc₂.symm ⟨(ιS₂ z).1, hz⟩)
            else
              Sum.inr (ιc'₂.symm ⟨(ιS₂ z).1,
                (Finset.mem_union.mp (ιS₂ z).2).resolve_left hz⟩)
          left_inv := fun x ↦ by
            dsimp only
            rcases x with i | j
            · have hmem : (ιc₂ i).1 ∈ (φ c).1.support := (ιc₂ i).2
              simp [hmem]
            · have hnot : (ιc'₂ j).1 ∉ (φ c).1.support :=
                Finset.disjoint_right.mp hdisj₂ (ιc'₂ j).2
              simp [hnot]
          right_inv := fun z ↦ by
            dsimp only
            split_ifs with hz
            · apply ιS₂.injective; ext; simp
            · apply ιS₂.injective; ext; simp }
      have he₁ : IsOrderShuffle e₁ :=
        ⟨fun a b hab ↦ ιS₁.symm.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr
          (Subtype.coe_lt_coe.mpr (ιc₁.lt_iff_lt.mpr hab))),
         fun a b hab ↦ ιS₁.symm.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr
          (Subtype.coe_lt_coe.mpr (ιc'₁.lt_iff_lt.mpr hab)))⟩
      have he₂ : IsOrderShuffle e₂ :=
        ⟨fun a b hab ↦ ιS₂.symm.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr
          (Subtype.coe_lt_coe.mpr (ιc₂.lt_iff_lt.mpr hab))),
         fun a b hab ↦ ιS₂.symm.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr
          (Subtype.coe_lt_coe.mpr (ιc'₂.lt_iff_lt.mpr hab)))⟩
      have hS₁_inv : ∀ x ∈ S₁, π₁.1 x ∈ S₁ := by
        intro x hx
        rcases Finset.mem_union.mp hx with hxc | hxc'
        · apply Finset.mem_union_left
          rw [← (Perm.mem_cycleFactorsFinset_iff.mp c.2).2 x hxc]
          exact Perm.apply_mem_support.mpr hxc
        · apply Finset.mem_union_right
          rw [← (Perm.mem_cycleFactorsFinset_iff.mp c'.2).2 x hxc']
          exact Perm.apply_mem_support.mpr hxc'
      have hS₂_inv : ∀ y ∈ S₂, π₂.1 y ∈ S₂ := by
        intro y hy
        rcases Finset.mem_union.mp hy with hyc | hyc'
        · apply Finset.mem_union_left
          rw [← (Perm.mem_cycleFactorsFinset_iff.mp (φ c).2).2 y hyc]
          exact Perm.apply_mem_support.mpr hyc
        · apply Finset.mem_union_right
          rw [← (Perm.mem_cycleFactorsFinset_iff.mp (φ c').2).2 y hyc']
          exact Perm.apply_mem_support.mpr hyc'
      let α : Perm (Fin r) := cycleOfIndex (cycleIndex hk π₁.2 c.2)
      let β : Perm (Fin s) := cycleOfIndex (cycleIndex hk π₁.2 c'.2)
      -- Identify `e₁.permCongr (Perm.sumCongr α β)` with
      -- `(finCongr hS₁_card).permCongr (restrictPerm π₁ S₁)`
      have hcomp₁ : (e₁.permCongr (Perm.sumCongr α β)).descentCount ≤ 1 := by
        have heq : e₁.permCongr (Perm.sumCongr α β) =
            (finCongr hS₁_card).permCongr (restrictPerm π₁.1 S₁ hS₁_inv) := by
          ext z
          have h1 := orderIsoOfFin_restrictPerm π₁.1 S₁ hS₁_inv (finCongr hS₁_card.symm z)
          have hι : (S₁.orderIsoOfFin rfl (finCongr hS₁_card.symm z)).1 = (ιS₁ z).1 := by
            simp [ιS₁]
          have hι' : (S₁.orderIsoOfFin rfl
              (restrictPerm π₁.1 S₁ hS₁_inv (finCongr hS₁_card.symm z))).1 =
              (ιS₁ ((finCongr hS₁_card).permCongr (restrictPerm π₁.1 S₁ hS₁_inv) z)).1 := by
            simp [ιS₁, Equiv.permCongr_apply]
          rw [hι', hι] at h1
          have h1_val :
              ((finCongr hS₁_card).permCongr (restrictPerm π₁.1 S₁ hS₁_inv) z).1 =
              (ιS₁.symm ⟨π₁.1 (ιS₁ z).1, hS₁_inv (ιS₁ z).1 (ιS₁ z).2⟩).1 := by
            have h1_sub :
                ιS₁ ((finCongr hS₁_card).permCongr (restrictPerm π₁.1 S₁ hS₁_inv) z) =
                ⟨π₁.1 (ιS₁ z).1, hS₁_inv (ιS₁ z).1 (ιS₁ z).2⟩ := Subtype.ext h1
            exact congrArg Fin.val (Equiv.eq_symm_apply ιS₁.toEquiv |>.mpr h1_sub)
          dsimp only [Equiv.permCongr_apply] at h1_val ⊢
          rw [h1_val]
          dsimp only [e₁, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
          split_ifs with hz
          · simp only [Perm.sumCongr_apply, Sum.map_inl, Sum.elim_inl]
            have h2 := orderIsoOfFin_restrictPerm π₁.1 c.1.support
              (fun x hx ↦ by
                rw [← (Perm.mem_cycleFactorsFinset_iff.mp c.2).2 x hx]
                exact Perm.apply_mem_support.mpr hx) (ιc₁.symm ⟨(ιS₁ z).1, hz⟩)
            rw [restrictPerm_eq_cycleOfIndex hk π₁.2 c.2] at h2
            change (ιc₁ (α (ιc₁.symm ⟨(ιS₁ z).1, hz⟩))).1 = _ at h2
            congr 1
            apply ιS₁.injective
            apply Subtype.ext
            simp only [ιc₁, OrderIso.apply_symm_apply] at h2 ⊢
            exact h2
          · simp only [Perm.sumCongr_apply, Sum.map_inr, Sum.elim_inr]
            have h2 := orderIsoOfFin_restrictPerm π₁.1 c'.1.support
              (fun x hx ↦ by
                rw [← (Perm.mem_cycleFactorsFinset_iff.mp c'.2).2 x hx]
                exact Perm.apply_mem_support.mpr hx)
              (ιc'₁.symm ⟨(ιS₁ z).1, (Finset.mem_union.mp (ιS₁ z).2).resolve_left hz⟩)
            rw [restrictPerm_eq_cycleOfIndex hk π₁.2 c'.2] at h2
            change (ιc'₁ (β (ιc'₁.symm ⟨(ιS₁ z).1, _⟩))).1 = _ at h2
            congr 1
            apply ιS₁.injective
            apply Subtype.ext
            simp only [ιc'₁, OrderIso.apply_symm_apply] at h2 ⊢
            exact h2
        rw [heq, descentCount_finCongr_permCongr hS₁_card]
        have hπ₁_des : π₁.1.descentCount ≤ 1 :=
          (mem_grassmannianRootFinset_iff.mp π₁.2).1
        exact restrictPerm_descentCount_le_one hπ₁_des S₁ hS₁_inv
      have hcomp₂ : (e₂.permCongr (Perm.sumCongr α β)).descentCount ≤ 1 := by
        have heq : e₂.permCongr (Perm.sumCongr α β) =
            (finCongr hS₂_card).permCongr (restrictPerm π₂.1 S₂ hS₂_inv) := by
          ext z
          have h1 := orderIsoOfFin_restrictPerm π₂.1 S₂ hS₂_inv (finCongr hS₂_card.symm z)
          have hι : (S₂.orderIsoOfFin rfl (finCongr hS₂_card.symm z)).1 = (ιS₂ z).1 := by
            simp [ιS₂]
          have hι' : (S₂.orderIsoOfFin rfl
              (restrictPerm π₂.1 S₂ hS₂_inv (finCongr hS₂_card.symm z))).1 =
              (ιS₂ ((finCongr hS₂_card).permCongr (restrictPerm π₂.1 S₂ hS₂_inv) z)).1 := by
            simp [ιS₂, Equiv.permCongr_apply]
          rw [hι', hι] at h1
          have h1_val :
              ((finCongr hS₂_card).permCongr (restrictPerm π₂.1 S₂ hS₂_inv) z).1 =
              (ιS₂.symm ⟨π₂.1 (ιS₂ z).1, hS₂_inv (ιS₂ z).1 (ιS₂ z).2⟩).1 := by
            have h1_sub :
                ιS₂ ((finCongr hS₂_card).permCongr (restrictPerm π₂.1 S₂ hS₂_inv) z) =
                ⟨π₂.1 (ιS₂ z).1, hS₂_inv (ιS₂ z).1 (ιS₂ z).2⟩ := Subtype.ext h1
            exact congrArg Fin.val (Equiv.eq_symm_apply ιS₂.toEquiv |>.mpr h1_sub)
          dsimp only [Equiv.permCongr_apply] at h1_val ⊢
          rw [h1_val]
          dsimp only [e₂, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
          have hidx_fn :
              ∀ (p₁ p₂ : GrassmannianRootIndex k) (hp : p₁ = p₂) (y : Fin p₁.1.1),
                cycleOfIndex p₁ y =
                  finCongr (congrArg (fun p : GrassmannianRootIndex k ↦ p.1.1) hp).symm
                    (cycleOfIndex p₂
                      (finCongr (congrArg (fun p : GrassmannianRootIndex k ↦ p.1.1) hp) y)) := by
            rintro p₁ p₂ rfl y
            rfl
          split_ifs with hz
          · simp only [Perm.sumCongr_apply, Sum.map_inl, Sum.elim_inl]
            let j₂ : Fin (φ c).1.support.card :=
              finCongr (hφ_card c).symm (ιc₂.symm ⟨(ιS₂ z).1, hz⟩)
            have h2 := orderIsoOfFin_restrictPerm π₂.1 (φ c).1.support
              (fun x hx ↦ by
                rw [← (Perm.mem_cycleFactorsFinset_iff.mp (φ c).2).2 x hx]
                exact Perm.apply_mem_support.mpr hx) j₂
            rw [restrictPerm_eq_cycleOfIndex hk π₂.2 (φ c).2] at h2
            have h2' := congrArg (fun x ↦ ((φ c).1.support.orderIsoOfFin rfl x).1)
              (hidx_fn _ _ (hφ_idx c) j₂)
            replace h2 := h2'.symm.trans h2
            have hjj :
                finCongr (congrArg (fun p : GrassmannianRootIndex k ↦ p.1.1) (hφ_idx c)) j₂ =
                  ιc₂.symm ⟨(ιS₂ z).1, hz⟩ := by
              apply Fin.ext; rfl
            rw [hjj] at h2
            have hιc₂_eq : ∀ y : Fin r,
                (ιc₂ y).1 =
                  ((φ c).1.support.orderIsoOfFin rfl (finCongr (hφ_card c).symm y)).1 := by
              intro y
              simp only [ιc₂, OrderIso.trans_apply]
              congr 2
            have h4 : (ιc₂ (α (ιc₂.symm ⟨(ιS₂ z).1, hz⟩))).1 = π₂.1 (ιS₂ z).1 := by
              rw [hιc₂_eq]
              refine h2.trans ?_
              rw [← hιc₂_eq (ιc₂.symm ⟨(ιS₂ z).1, hz⟩), OrderIso.apply_symm_apply]
            congr 1
            apply ιS₂.injective
            apply Subtype.ext
            simp only [OrderIso.apply_symm_apply]
            exact h4
          · simp only [Perm.sumCongr_apply, Sum.map_inr, Sum.elim_inr]
            let j'₂ : Fin (φ c').1.support.card :=
              finCongr (hφ_card c').symm
                (ιc'₂.symm ⟨(ιS₂ z).1, (Finset.mem_union.mp (ιS₂ z).2).resolve_left hz⟩)
            have h2 := orderIsoOfFin_restrictPerm π₂.1 (φ c').1.support
              (fun x hx ↦ by
                rw [← (Perm.mem_cycleFactorsFinset_iff.mp (φ c').2).2 x hx]
                exact Perm.apply_mem_support.mpr hx) j'₂
            rw [restrictPerm_eq_cycleOfIndex hk π₂.2 (φ c').2] at h2
            have h2' := congrArg (fun x ↦ ((φ c').1.support.orderIsoOfFin rfl x).1)
              (hidx_fn _ _ (hφ_idx c') j'₂)
            replace h2 := h2'.symm.trans h2
            have hjj :
                finCongr (congrArg (fun p : GrassmannianRootIndex k ↦ p.1.1) (hφ_idx c')) j'₂ =
                  ιc'₂.symm ⟨(ιS₂ z).1, (Finset.mem_union.mp (ιS₂ z).2).resolve_left hz⟩ := by
              apply Fin.ext; rfl
            rw [hjj] at h2
            have hιc'₂_eq : ∀ y : Fin s,
                (ιc'₂ y).1 =
                  ((φ c').1.support.orderIsoOfFin rfl (finCongr (hφ_card c').symm y)).1 := by
              intro y
              simp only [ιc'₂, OrderIso.trans_apply]
              congr 2
            have h4 :
                (ιc'₂ (β (ιc'₂.symm ⟨(ιS₂ z).1,
                  (Finset.mem_union.mp (ιS₂ z).2).resolve_left hz⟩))).1 = π₂.1 (ιS₂ z).1 := by
              rw [hιc'₂_eq]
              refine h2.trans ?_
              rw [← hιc'₂_eq (ιc'₂.symm ⟨(ιS₂ z).1,
                (Finset.mem_union.mp (ιS₂ z).2).resolve_left hz⟩), OrderIso.apply_symm_apply]
            congr 1
            apply ιS₂.injective
            apply Subtype.ext
            simp only [OrderIso.apply_symm_apply]
            exact h4
        rw [heq, descentCount_finCongr_permCongr hS₂_card]
        have hπ₂_des : π₂.1.descentCount ≤ 1 :=
          (mem_grassmannianRootFinset_iff.mp π₂.2).1
        exact restrictPerm_descentCount_le_one hπ₂_des S₂ hS₂_inv
      obtain ⟨hdisj_e, _⟩ := determined_order_same_or_swap α β
        (cycleOfIndex_isCycle _) (cycleOfIndex_card _) (cycleOfIndex_descentCount _)
        (cycleOfIndex_isCycle _) (cycleOfIndex_card _) (cycleOfIndex_descentCount _)
        e₁ e₂ he₁ he₂ hcomp₁ hcomp₂
      have he_eq : e₁ = e₂ := by
        rcases hdisj_e with heq | ⟨hrs, hαβ, hswap⟩
        · exact heq
        · exfalso
          have hαβ' : (finCongr hrs).permCongr α = β := by
            have hgen : ∀ (r' s' : ℕ) (h : r' = s') (a : Perm (Fin r')) (b : Perm (Fin s')),
                h ▸ a = b → (finCongr h).permCongr a = b := by
              rintro r' _ rfl a b rfl
              ext x; rfl
            exact hgen r s hrs α β hαβ
          have hp_eq : cycleIndex hk π₁.2 c.2 = cycleIndex hk π₁.2 c'.2 :=
            cycleOfIndex_injective hrs hαβ'
          have hr_pos : 0 < r :=
            (Perm.mem_cycleFactorsFinset_iff.mp c.2).1.nonempty_support.card_pos
          have hs_pos : 0 < s :=
            (Perm.mem_cycleFactorsFinset_iff.mp c'.2).1.nonempty_support.card_pos
          have h0_c : (ιc₁ ⟨0, hr_pos⟩).1 = minElt c.1 := by
            rw [hmin_spec c.2]
            apply le_antisymm
            · refine Finset.le_min' c.1.support _ _ fun x hx ↦ ?_
              have hlt : ⟨0, hr_pos⟩ ≤ ιc₁.symm ⟨x, hx⟩ := Nat.zero_le _
              have hle := Subtype.coe_le_coe.mpr (ιc₁.le_iff_le.mpr hlt)
              simpa using hle
            · exact Finset.min'_le c.1.support _ (ιc₁ ⟨0, hr_pos⟩).2
          have h0_c' : (ιc'₁ ⟨0, hs_pos⟩).1 = minElt c'.1 := by
            rw [hmin_spec c'.2]
            apply le_antisymm
            · refine Finset.le_min' c'.1.support _ _ fun x hx ↦ ?_
              have hlt : ⟨0, hs_pos⟩ ≤ ιc'₁.symm ⟨x, hx⟩ := Nat.zero_le _
              have hle := Subtype.coe_le_coe.mpr (ιc'₁.le_iff_le.mpr hlt)
              simpa using hle
            · exact Finset.min'_le c'.1.support _ (ιc'₁ ⟨0, hs_pos⟩).2
          have h0_φc : (ιc₂ ⟨0, hr_pos⟩).1 = minElt (φ c).1 := by
            rw [hmin_spec (φ c).2]
            apply le_antisymm
            · refine Finset.le_min' (φ c).1.support _ _ fun x hx ↦ ?_
              have hlt : ⟨0, hr_pos⟩ ≤ ιc₂.symm ⟨x, hx⟩ := Nat.zero_le _
              have hle := Subtype.coe_le_coe.mpr (ιc₂.le_iff_le.mpr hlt)
              simpa using hle
            · exact Finset.min'_le (φ c).1.support _ (ιc₂ ⟨0, hr_pos⟩).2
          have h0_φc' : (ιc'₂ ⟨0, hs_pos⟩).1 = minElt (φ c').1 := by
            rw [hmin_spec (φ c').2]
            apply le_antisymm
            · refine Finset.le_min' (φ c').1.support _ _ fun x hx ↦ ?_
              have hlt : ⟨0, hs_pos⟩ ≤ ιc'₂.symm ⟨x, hx⟩ := Nat.zero_le _
              have hle := Subtype.coe_le_coe.mpr (ιc'₂.le_iff_le.mpr hlt)
              simpa using hle
            · exact Finset.min'_le (φ c').1.support _ (ιc'₂ ⟨0, hs_pos⟩).2
          have hsw0 : e₂ (Sum.inl ⟨0, hr_pos⟩) = e₁ (Sum.inr ⟨0, hs_pos⟩) := by
            have := hswap (Sum.inl ⟨0, hr_pos⟩)
            simpa using this
          have hsw1 : e₂ (Sum.inr ⟨0, hs_pos⟩) = e₁ (Sum.inl ⟨0, hr_pos⟩) := by
            have := hswap (Sum.inr ⟨0, hs_pos⟩)
            simpa using this
          have hrel1 : minElt c.1 < minElt c'.1 ↔ minElt (φ c').1 < minElt (φ c).1 := by
            rw [← h0_c, ← h0_c', ← h0_φc, ← h0_φc']
            have h1 : (ιc₁ ⟨0, hr_pos⟩).1 < (ιc'₁ ⟨0, hs_pos⟩).1 ↔
                e₁ (Sum.inl ⟨0, hr_pos⟩) < e₁ (Sum.inr ⟨0, hs_pos⟩) :=
              Subtype.mk_lt_mk.symm.trans ιS₁.symm.lt_iff_lt.symm
            have h2 : (ιc'₂ ⟨0, hs_pos⟩).1 < (ιc₂ ⟨0, hr_pos⟩).1 ↔
                e₂ (Sum.inr ⟨0, hs_pos⟩) < e₂ (Sum.inl ⟨0, hr_pos⟩) :=
              Subtype.mk_lt_mk.symm.trans ιS₂.symm.lt_iff_lt.symm
            rw [h1, h2, hsw0, hsw1]
          have hrel2 := hφ_same_mono c' c hp_eq.symm
          have hrel1' : minElt c'.1 < minElt c.1 ↔ minElt (φ c).1 < minElt (φ c').1 := by
            rw [← h0_c, ← h0_c', ← h0_φc, ← h0_φc']
            have h1 : (ιc'₁ ⟨0, hs_pos⟩).1 < (ιc₁ ⟨0, hr_pos⟩).1 ↔
                e₁ (Sum.inr ⟨0, hs_pos⟩) < e₁ (Sum.inl ⟨0, hr_pos⟩) :=
              Subtype.mk_lt_mk.symm.trans ιS₁.symm.lt_iff_lt.symm
            have h2 : (ιc₂ ⟨0, hr_pos⟩).1 < (ιc'₂ ⟨0, hs_pos⟩).1 ↔
                e₂ (Sum.inl ⟨0, hr_pos⟩) < e₂ (Sum.inr ⟨0, hs_pos⟩) :=
              Subtype.mk_lt_mk.symm.trans ιS₂.symm.lt_iff_lt.symm
            rw [h1, h2, hsw0, hsw1]
          rcases lt_or_gt_of_ne (fun h ↦ hcc' (Subtype.ext
            (hmin_inj₁ (cycleIndex hk π₁.2 c.2)
              (Finset.mem_filter.mpr ⟨c.2, c.2, rfl⟩)
              (Finset.mem_filter.mpr ⟨c'.2, c'.2, hp_eq.symm⟩) h))) with hlt | hgt
          · exact lt_asymm (hrel1.mp hlt) ((hφ_same_mono c c' hp_eq).mp hlt)
          · exact lt_asymm (hrel1'.mp hgt) (hrel2.mp hgt)
      let iu := ιc₁.symm ⟨u, hu⟩
      let jv := ιc'₁.symm ⟨v, hv⟩
      have hu_eq : (ιc₁ iu).1 = u := by simp [iu]
      have hv_eq : (ιc'₁ jv).1 = v := by simp [jv]
      have hψu_eq : ψ u = (ιc₂ iu).1 := by
        rw [hψ_on_cycle c u hu]
        simp [mapCycle, finOrderIsoCongr, iu, ιc₁, ιc₂]
      have hψv_eq : ψ v = (ιc'₂ jv).1 := by
        rw [hψ_on_cycle c' v hv]
        simp [mapCycle, finOrderIsoCongr, jv, ιc'₁, ιc'₂]
      have he1_lt : e₁ (Sum.inl iu) < e₁ (Sum.inr jv) := by
        refine ιS₁.symm.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr ?_)
        rw [hu_eq, hv_eq]
        exact huv
      rw [he_eq] at he1_lt
      have he2_lt : (ιc₂ iu).1 < (ιc'₂ jv).1 :=
        Subtype.mk_lt_mk.mp (ιS₂.symm.lt_iff_lt.mp he1_lt)
      rw [hψu_eq, hψv_eq]
      exact he2_lt
  have hψ_id : ψ = Equiv.refl (Fin (m + 1)) := strictMono_equiv_fin_eq_refl ψ hψ_mono
  ext x
  have h1 := hψ_conj x
  rw [hψ_id] at h1
  exact congrArg Fin.val h1.symm

/-- Canonical bijection between Grassmannian $k$-th roots of the identity in $\mathfrak{S}_n$
with $\pi(0) \neq 0, \pi(n - 1) \neq n - 1$ and non-negative integer solutions to
$\sum_{d \in \mathcal{D}_k} d \sum_{i = 1}^{N_d} x_{d, i} = n$. -/
noncomputable def grassmannianRootEquivSol (n k : ℕ) (hk : 0 < k) :
    grassmannianRootFinset n k ≃ grassmannianRootSolFinset n k :=
  Equiv.ofBijective (rootToSol hk)
    ⟨rootToSol_injective hk, fun x ↦ ⟨solToRoot x, rootToSol_solToRoot hk x⟩⟩

/-! ### Theorem 1.4 (`\label{thr:Grassmanianqthpower}`) -/

/-- **Theorem 1.4 (`\label{thr:Grassmanianqthpower}`, lines 99–104)**: for every $k \ge 2$ and
$n \ge 0$, the number of Grassmannian permutations $\pi \in \mathfrak{S}_n$ with $\pi(1) \neq 1$,
$\pi(n) \neq n$, and $\pi^k = \mathrm{id}$ equals the number of non-negative integer solutions to
$\sum_{d \in \mathcal{D}_k} d \sum_{i = 1}^{N_d} x_{d, i} = n$. -/
theorem card_grassmannianRoot_eq_card_solutions (n k : ℕ) (hk : 2 ≤ k) :
    (grassmannianRootFinset n k).card = (grassmannianRootSolFinset n k).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (grassmannianRootEquivSol n k (by omega))

/-! ### Prime specialization (`\label{thr:Grassmanianqthpower}`, line 105) -/

private lemma card_tuple_sum_eq_choose : ∀ (N' m : ℕ),
    ((Fintype.piFinset fun _ : Fin (N' + 1) ↦ Finset.range (m + 1)).filter fun y ↦
      ∑ i : Fin (N' + 1), y i = m).card = Nat.choose (m + N') N'
  | 0, m => by
    have huniq :
        ((Fintype.piFinset fun _ : Fin 1 ↦ Finset.range (m + 1)).filter fun y ↦
          ∑ i : Fin 1, y i = m) = {fun _ ↦ m} := by
      ext y
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
        Fin.sum_univ_one, Finset.mem_singleton]
      refine ⟨fun ⟨_, hy⟩ ↦ funext fun i ↦ ?_, ?_⟩
      · rw [Subsingleton.elim i 0]; exact hy
      · rintro rfl
        exact ⟨fun _ ↦ Nat.lt_succ_self m, rfl⟩
    rw [huniq, Finset.card_singleton, add_zero, Nat.choose_zero_right]
  | N' + 1, 0 => by
    have huniq :
        ((Fintype.piFinset fun _ : Fin (N' + 2) ↦ Finset.range 1).filter fun y ↦
          ∑ i : Fin (N' + 2), y i = 0) = {0} := by
      ext y
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
        Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies, Finset.mem_singleton]
      refine ⟨fun ⟨_, hy⟩ ↦ funext hy, ?_⟩
      rintro rfl
      exact ⟨fun _ ↦ Nat.zero_lt_one, fun _ ↦ rfl⟩
    rw [huniq, Finset.card_singleton, zero_add, Nat.choose_self]
  | N' + 1, m + 1 => by
    let S := (Fintype.piFinset fun _ : Fin (N' + 2) ↦ Finset.range (m + 2)).filter fun y ↦
      ∑ i : Fin (N' + 2), y i = m + 1
    let S₀ := S.filter fun y ↦ y 0 = 0
    let S₁ := S.filter fun y ↦ y 0 ≠ 0
    have hpart : S = S₀ ∪ S₁ := by
      ext y; simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint S₀ S₁ := by
      rw [Finset.disjoint_left]
      intro y hy₀ hy₁
      simp only [S₀, S₁, Finset.mem_filter] at hy₀ hy₁
      exact hy₁.2 hy₀.2
    have hcard₀ : S₀.card =
        ((Fintype.piFinset fun _ : Fin (N' + 1) ↦ Finset.range (m + 2)).filter fun z ↦
          ∑ i : Fin (N' + 1), z i = m + 1).card := by
      refine Finset.card_bij (fun y _ ↦ Fin.tail y) (fun y hy ↦ ?_)
        (fun y₁ hy₁ y₂ hy₂ heq ↦ ?_) (fun z hz ↦ ?_)
      · simp only [S₀, S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hy ⊢
        refine ⟨fun i ↦ hy.1.1 i.succ, ?_⟩
        have hsum := hy.1.2
        rw [Fin.sum_univ_succ, hy.2, zero_add] at hsum
        exact hsum
      · simp only [S₀, Finset.mem_filter] at hy₁ hy₂
        ext i
        refine Fin.cases ?_ (fun j ↦ congrFun heq j) i
        rw [hy₁.2, hy₂.2]
      · simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hz
        refine ⟨(Fin.cons 0 z : Fin (N' + 2) → ℕ), ?_, by ext i; simp⟩
        simp only [S₀, S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
          Fin.cons_zero, and_true]
        refine ⟨fun i ↦ Fin.cases (Nat.zero_lt_succ _) hz.1 i, ?_⟩
        rw [Fin.sum_univ_succ, Fin.cons_zero, zero_add]
        exact hz.2
    have hcard₁ : S₁.card =
        ((Fintype.piFinset fun _ : Fin (N' + 2) ↦ Finset.range (m + 1)).filter fun z ↦
          ∑ i : Fin (N' + 2), z i = m).card := by
      refine Finset.card_bij
        (fun y _ i ↦ if i = 0 then y 0 - 1 else y i)
        (fun y hy ↦ ?_) (fun y₁ hy₁ y₂ hy₂ heq ↦ ?_) (fun z hz ↦ ?_)
      · simp only [S₁, S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hy ⊢
        have hy0_pos : 1 ≤ y 0 := Nat.one_le_iff_ne_zero.mpr hy.2
        have hsum := hy.1.2
        rw [Fin.sum_univ_succ] at hsum
        refine ⟨fun i ↦ ?_, ?_⟩
        · split_ifs with hi
          · subst hi; omega
          · have hle : y i ≤ ∑ j : Fin (N' + 1), y j.succ := by
              obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
              exact Finset.single_le_sum (f := fun j : Fin (N' + 1) ↦ y j.succ)
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
            omega
        · rw [Fin.sum_univ_succ]
          simp only [↓reduceIte, Fin.succ_ne_zero]
          omega
      · simp only [S₁, Finset.mem_filter] at hy₁ hy₂
        have h1 : 1 ≤ y₁ 0 := Nat.one_le_iff_ne_zero.mpr hy₁.2
        have h2 : 1 ≤ y₂ 0 := Nat.one_le_iff_ne_zero.mpr hy₂.2
        ext i
        by_cases hi : i = 0
        · subst hi
          have h0 := congrFun heq 0
          simp only [↓reduceIte] at h0
          omega
        · have h0 := congrFun heq i
          simpa [hi] using h0
      · simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hz
        refine ⟨fun i ↦ if i = 0 then z 0 + 1 else z i, ?_, ?_⟩
        · simp only [S₁, S, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
          refine ⟨⟨fun i ↦ ?_, ?_⟩, ?_⟩
          · split_ifs with hi
            · subst hi; have := hz.1 0; omega
            · have := hz.1 i; omega
          · rw [Fin.sum_univ_succ] at hz ⊢
            simp only [↓reduceIte, Fin.succ_ne_zero]
            omega
          · simp
        · ext i
          by_cases hi : i = 0
          · subst hi; simp
          · simp [hi]
    change S.card = Nat.choose ((m + 1) + (N' + 1)) (N' + 1)
    rw [hpart, Finset.card_union_of_disjoint hdisj, hcard₀, hcard₁,
      card_tuple_sum_eq_choose N' (m + 1), card_tuple_sum_eq_choose (N' + 1) m]
    have hidx1 : (m + 1) + N' = m + N' + 1 := by omega
    have hidx2 : m + (N' + 1) = m + N' + 1 := by omega
    have hidx3 : (m + 1) + (N' + 1) = m + N' + 1 + 1 := by omega
    rw [hidx1, hidx2, hidx3]
    exact (Nat.choose_succ_succ (m + N' + 1) N').symm

/-- **Theorem 1.4, prime specialization (`\label{thr:Grassmanianqthpower}`, line 105)**: for any
prime $p \ge 2$, $N_p = (2^p - 2) / p$ and the number of Grassmannian permutations
$\pi \in \mathfrak{S}_n$ with $\pi(1) \neq 1$, $\pi(n) \neq n$, and $\pi^p = \mathrm{id}$ equals
$\binom{n / p + N_p - 1}{N_p - 1}$ if $p \mid n$, and $0$ otherwise. -/
theorem card_grassmannianRoot_prime (n p : ℕ) (hp : p.Prime) :
    Perm.grassmannianCycleCount p = (2 ^ p - 2) / p ∧
      (grassmannianRootFinset n p).card =
        if p ∣ n then
          Nat.choose (n / p + Perm.grassmannianCycleCount p - 1)
            (Perm.grassmannianCycleCount p - 1)
        else 0 := by
  refine ⟨Perm.grassmannianCycleCount_prime hp, ?_⟩
  rw [card_grassmannianRoot_eq_card_solutions n p hp.two_le]
  have hdiv : p.divisors.erase 1 = {p} := by
    rw [hp.divisors]
    ext d
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hne1, h⟩ ↦ h.resolve_left hne1, fun h ↦ ⟨h ▸ hp.ne_one, Or.inr h⟩⟩
  let eIdx : GrassmannianRootIndex p ≃ Fin (Perm.grassmannianCycleCount p) :=
    { toFun := fun q ↦
        have hq : q.1.1 = p := Finset.mem_singleton.mp (hdiv ▸ q.1.2)
        finCongr (congrArg Perm.grassmannianCycleCount hq) q.2
      invFun := fun i ↦ ⟨⟨p, hdiv ▸ Finset.mem_singleton_self p⟩, i⟩
      left_inv := fun ⟨⟨d, hd⟩, i⟩ ↦ by
        have hd' : d = p := Finset.mem_singleton.mp (hdiv ▸ hd)
        subst hd'
        rfl
      right_inv := fun i ↦ rfl }
  have hN_pos : 1 ≤ Perm.grassmannianCycleCount p :=
    Perm.one_le_grassmannianCycleCount hp.two_le
  obtain ⟨N', hN'⟩ : ∃ N', Perm.grassmannianCycleCount p = N' + 1 :=
    ⟨Perm.grassmannianCycleCount p - 1, (Nat.sub_add_cancel hN_pos).symm⟩
  split_ifs with hdvd
  · obtain ⟨m, rfl⟩ := hdvd
    rw [Nat.mul_div_cancel_left m hp.pos, hN', Nat.add_sub_cancel, Nat.add_succ_sub_one]
    have hbij : (grassmannianRootSolFinset (p * m) p).card =
        ((Fintype.piFinset fun _ : Fin (N' + 1) ↦ Finset.range (m + 1)).filter fun y ↦
          ∑ i : Fin (N' + 1), y i = m).card := by
      refine Finset.card_bij
        (fun x _ i ↦ x (eIdx.symm (finCongr hN'.symm i)))
        (fun x hx ↦ ?_) (fun x₁ _ x₂ _ heq ↦ ?_) (fun y hy ↦ ?_)
      · rw [mem_grassmannianRootSolFinset_iff] at hx
        have hsum_y : p * ∑ i : Fin (N' + 1), x (eIdx.symm (finCongr hN'.symm i)) = p * m := by
          calc p * ∑ i : Fin (N' + 1), x (eIdx.symm (finCongr hN'.symm i))
              = ∑ i : Fin (N' + 1), p * x (eIdx.symm (finCongr hN'.symm i)) :=
                Finset.mul_sum _ _ _
            _ = ∑ j : Fin (Perm.grassmannianCycleCount p), p * x (eIdx.symm j) :=
                Equiv.sum_comp (finCongr hN'.symm) (fun j ↦ p * x (eIdx.symm j))
            _ = ∑ q : GrassmannianRootIndex p, q.1.1 * x q := by
                rw [← Equiv.sum_comp eIdx.symm (fun q ↦ q.1.1 * x q)]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                have hq : (eIdx.symm j).1.1 = p := rfl
                rw [hq]
            _ = p * m := hx
        have hm_eq : ∑ i : Fin (N' + 1), x (eIdx.symm (finCongr hN'.symm i)) = m :=
          Nat.eq_of_mul_eq_mul_left hp.pos hsum_y
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
        refine ⟨fun i ↦ ?_, hm_eq⟩
        have hle : x (eIdx.symm (finCongr hN'.symm i)) ≤
            ∑ j : Fin (N' + 1), x (eIdx.symm (finCongr hN'.symm j)) :=
          Finset.single_le_sum (f := fun j : Fin (N' + 1) ↦ x (eIdx.symm (finCongr hN'.symm j)))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega
      · ext q
        have h0 := congrFun heq (finCongr hN' (eIdx q))
        simpa using h0
      · simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hy
        refine ⟨fun q ↦ y (finCongr hN' (eIdx q)), ?_, ?_⟩
        · rw [mem_grassmannianRootSolFinset_iff]
          calc ∑ q : GrassmannianRootIndex p, q.1.1 * y (finCongr hN' (eIdx q))
              = ∑ q : GrassmannianRootIndex p, p * y (finCongr hN' (eIdx q)) := by
                refine Finset.sum_congr rfl fun q _ ↦ ?_
                have hq : q.1.1 = p := Finset.mem_singleton.mp (hdiv ▸ q.1.2)
                rw [hq]
            _ = p * ∑ q : GrassmannianRootIndex p, y (finCongr hN' (eIdx q)) :=
                (Finset.mul_sum _ _ _).symm
            _ = p * ∑ i : Fin (N' + 1), y i := by
                congr 1
                exact Equiv.sum_comp (eIdx.trans (finCongr hN')) y
            _ = p * m := by rw [hy.2]
        · ext i
          simp
    rw [hbij, card_tuple_sum_eq_choose N' m]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_grassmannianRootSolFinset_iff] at hx
    apply hdvd
    rw [← hx]
    refine Finset.dvd_sum fun q _ ↦ ?_
    have hq : q.1.1 = p := Finset.mem_singleton.mp (hdiv ▸ q.1.2)
    rw [hq]
    exact dvd_mul_right p (x q)

end Papers.arxiv_2408_01211
