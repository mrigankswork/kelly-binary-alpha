import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# Theorem A′: binary α + Kelly-strategyproofness is impossible for general voting methods (3 voters, 4 candidates)

**Setting** (as in Holliday–Norman–Pacuit–Zahedian, HNPZ, for a fixed electorate of 3 voters).
- Candidates are `Fin 4`; voters are `Fin 3`.
- A ranking is a bijection `r : Fin 4 ≃ Fin 4` read as a position function: `r a` is the position of candidate `a`,
  and 0 is best. So voter `i` prefers `a` to `b` iff `P i a < P i b`.
- A voting method `F S P` picks a set of winners from the agenda `S` (the candidates present) for the profile `P`.
- HNPZ's methods act on profiles *over the candidate set S*. We model such a profile by full rankings together with
  the axiom `restrict`: `F S P` may depend only on how each voter orders the candidates of `S`. Every linear order
  on S extends to a ranking of `Fin 4`, so this is the same class of methods. In this encoding:
  - HNPZ's `F(P − y)` is `F (S.erase y) P`;
  - HNPZ's `F(P|{x,y})` is `F {x, y} P`.

**Axioms:**
* `sub`, `nonempty`: `F S P` is a nonempty subset of `S` (for nonempty `S`);
* `restrict`:  `F S P` depends only on the voters' orderings of `S`;
* `anon`:      permuting the voters does not change the outcome (anonymity);
* `neutral`:   renaming the candidates by `π` renames the winners (neutrality);
* `bqr`:       two-candidate agendas have exactly one winner. HNPZ's binary quasi-resoluteness asks this only when
               the pairwise margin is nonzero. With 3 voters every margin is odd, hence nonzero, so the two agree;
* `binAlpha`:  if `x ∈ F(S − y)` and `F({x, y}) = {x}`, then `F(S) ⊆ F(S − y)` (HNPZ's binary α);
* `kellySP`:   Kelly-strategyproofness. If profile `P'` differs from `P` only in voter `i`'s ballot, then `F S P'`
               is not Kelly-better than `F S P` for voter `i`'s true ranking `P i`. Kelly-better means `Z ≠ Y` and
               every `z ∈ Z` is weakly above every `y ∈ Y`.

`no_method` : no method satisfies all of these.

The proof follows `f1-binalpha-kelly/WRITEUP.md` §3.2 (steps G1–G5) on the three profiles (best-first notation)
P₁ = (0123, 1230, 3201), P₂ = (0123, 1230, 3021), P₃ = (0123, 1320, 3021).
- `decide` is used only on closed finite facts about these concrete profiles and on finite set enumerations of
  subsets of `Fin 4`.
- The general steps are the lemmas `pair_lemma` (majority on 2:1 pairs) and `cyc_lemma` (cyclic symmetry forces
  the whole 3-set).
-/

namespace KellyBinAlphaGeneral

abbrev Alt := Fin 4
abbrev Voter := Fin 3
abbrev Ranking := Equiv.Perm Alt
abbrev Profile := Voter → Ranking

/-- `P` and `Q` order the candidates of `S` identically, voter by voter. -/
def AgreeOn (S : Finset Alt) (P Q : Profile) : Prop :=
  ∀ i, ∀ a ∈ S, ∀ b ∈ S, (P i a < P i b ↔ Q i a < Q i b)

instance (S : Finset Alt) (P Q : Profile) : Decidable (AgreeOn S P Q) := by
  unfold AgreeOn; infer_instance

/-- Rename the candidates by `π`: candidate `π a` takes the position `a` had. -/
def relabel (π : Equiv.Perm Alt) (P : Profile) : Profile := fun i => π.symm.trans (P i)

/-- Voter with ranking `r` strictly prefers outcome `Z` to outcome `Y` under Kelly's extension. -/
def kellyBetter (r : Ranking) (Z Y : Finset Alt) : Prop :=
  Z ≠ Y ∧ ∀ z ∈ Z, ∀ y ∈ Y, z = y ∨ r z < r y

instance (r : Ranking) (Z Y : Finset Alt) : Decidable (kellyBetter r Z Y) := by
  unfold kellyBetter; infer_instance

structure Axioms (F : Finset Alt → Profile → Finset Alt) : Prop where
  sub : ∀ S P, F S P ⊆ S
  nonempty : ∀ S P, S.Nonempty → (F S P).Nonempty
  restrict : ∀ S P Q, AgreeOn S P Q → F S P = F S Q
  anon : ∀ (σ : Equiv.Perm Voter) S P, F S (P ∘ ⇑σ) = F S P
  neutral : ∀ (π : Equiv.Perm Alt) S P,
    F (S.map π.toEmbedding) (relabel π P) = (F S P).map π.toEmbedding
  bqr : ∀ S P, S.card = 2 → (F S P).card = 1
  binAlpha : ∀ S P x y, y ∈ S → x ∈ F (S.erase y) P → F {x, y} P = {x} → F S P ⊆ F (S.erase y) P
  kellySP : ∀ S P P' (i : Voter), (∀ j, j ≠ i → P' j = P j) → ¬ kellyBetter (P i) (F S P') (F S P)

/-! ### Concrete rankings: `⟨position of each candidate, candidates best first, _, _⟩` -/

def R0123 : Ranking := ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩
def R1230 : Ranking := ⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by decide⟩
def R3201 : Ranking := ⟨![2, 3, 1, 0], ![3, 2, 0, 1], by decide, by decide⟩
def R3021 : Ranking := ⟨![1, 3, 2, 0], ![3, 0, 2, 1], by decide, by decide⟩
def R1320 : Ranking := ⟨![3, 0, 2, 1], ![1, 3, 2, 0], by decide, by decide⟩
-- voter 0's misreports in the pair steps (0123 with two candidates swapped)
def R2103 : Ranking := ⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩
def R1023 : Ranking := ⟨![1, 0, 2, 3], ![1, 0, 2, 3], by decide, by decide⟩
def R0213 : Ranking := ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩
def R0321 : Ranking := ⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩

def P1 : Profile := ![R0123, R1230, R3201]
def P2 : Profile := ![R0123, R1230, R3021]
def P3 : Profile := ![R0123, R1320, R3021]
-- deviation profiles for the pair steps (voter 0 swaps the two candidates of the pair)
def P3d02 : Profile := ![R2103, R1320, R3021]
def P2d01 : Profile := ![R1023, R1230, R3021]
def P1d12 : Profile := ![R0213, R1230, R3201]
def P1d13 : Profile := ![R0321, R1230, R3201]

/-- Concrete permutations (given with their inverses). -/
def c012 : Equiv.Perm Alt := ⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩   -- 0→1→2→0
def c023 : Equiv.Perm Alt := ⟨![2, 1, 3, 0], ![3, 1, 0, 2], by decide, by decide⟩   -- 0→2→3→0
def c013 : Equiv.Perm Alt := ⟨![1, 3, 2, 0], ![3, 0, 2, 1], by decide, by decide⟩   -- 0→1→3→0
def sv12 : Equiv.Perm Voter := ⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩       -- swap voters 1, 2
def cv : Equiv.Perm Voter := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩         -- voters 0→1→2→0

/-- **G1.** On a pair where voter `i` ranks `a` above `b`, if swapping the candidates' names and permuting the
voters (`σ`) turns `P` into a profile `P'` that differs from `P` only in voter `i`'s ballot, then `a` wins. Otherwise
`b` wins, and voter `i` could move the outcome from `{b}` to `{a}` by reporting `P' i`. -/
theorem pair_lemma {F : Finset Alt → Profile → Finset Alt} (h : Axioms F) (P P' : Profile) (a b : Alt)
    (hab : a ≠ b) (i : Voter) (hi : P i a < P i b) (hP' : ∀ j, j ≠ i → ∀ x, P' j x = P j x)
    (σ : Equiv.Perm Voter) (hag : AgreeOn {a, b} (relabel (Equiv.swap a b) P ∘ ⇑σ) P') :
    F {a, b} P = {a} := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 (h.bqr {a, b} P (Finset.card_pair hab))
  have hcab : c ∈ ({a, b} : Finset Alt) := h.sub {a, b} P (by rw [hc]; exact Finset.mem_singleton_self c)
  rcases Finset.mem_insert.1 hcab with hca | hcb
  · rw [hc, hca]
  · rw [Finset.mem_singleton] at hcb
    rw [hcb] at hc
    exfalso
    have hS : ({a, b} : Finset Alt).map (Equiv.swap a b).toEmbedding = {a, b} := by
      rw [Finset.map_insert, Finset.map_singleton]
      simp only [Equiv.coe_toEmbedding, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact Finset.pair_comm b a
    have h1 := h.neutral (Equiv.swap a b) {a, b} P
    rw [hS, hc, Finset.map_singleton] at h1
    simp only [Equiv.coe_toEmbedding, Equiv.swap_apply_right] at h1
    have h3 : F {a, b} P' = {a} := by
      rw [← h.restrict _ _ _ hag, h.anon, h1]
    have hk := h.kellySP {a, b} P P' i (fun j hj => Equiv.ext (hP' j hj))
    rw [h3, hc] at hk
    apply hk
    refine ⟨fun heq => hab (Finset.singleton_injective heq), ?_⟩
    intro z hz y hy
    rw [Finset.mem_singleton] at hz hy
    rw [hz, hy]
    exact Or.inr hi

/-- **G2/G3.** If renaming the candidates by `π` (which fixes `S`) and permuting the voters by `σ` leaves the
profile unchanged on `S`, then `F S P` is a `π`-invariant nonempty set. If it also lies in `T`, and `T` is the only
such set, then `F S P = T`. -/
theorem cyc_lemma {F : Finset Alt → Profile → Finset Alt} (h : Axioms F) (π : Equiv.Perm Alt)
    (σ : Equiv.Perm Voter) (S T : Finset Alt) (P : Profile)
    (hS : S.map π.toEmbedding = S) (hag : AgreeOn S (relabel π P) (P ∘ ⇑σ)) (hne : S.Nonempty)
    (hT : F S P ⊆ T)
    (hfix : ∀ Z ∈ S.powerset, Z ⊆ T → Z.Nonempty → Z.map π.toEmbedding = Z → Z = T) : F S P = T := by
  have h1 := h.neutral π S P
  rw [hS, h.restrict _ _ _ hag, h.anon] at h1
  exact hfix _ (Finset.mem_powerset.2 (h.sub S P)) hT (h.nonempty S P hne) h1.symm

theorem no_method : ¬ ∃ F, Axioms F := by
  rintro ⟨F, h⟩
  -- G1: majority on the 2:1 pairs used below
  have p3_02 : F {0, 2} P3 = {0} :=
    pair_lemma h P3 P3d02 0 2 (by decide) 0 (by decide) (by decide) sv12 (by decide)
  have p2_01 : F {0, 1} P2 = {0} :=
    pair_lemma h P2 P2d01 0 1 (by decide) 0 (by decide) (by decide) sv12 (by decide)
  have p1_12 : F {1, 2} P1 = {1} :=
    pair_lemma h P1 P1d12 1 2 (by decide) 0 (by decide) (by decide) sv12 (by decide)
  have p1_13 : F {1, 3} P1 = {1} :=
    pair_lemma h P1 P1d13 1 3 (by decide) 0 (by decide) (by decide) sv12 (by decide)
  -- G2: the four Condorcet restrictions force the whole 3-set
  have c3 : F {0, 1, 3} P3 = {0, 1, 3} :=
    cyc_lemma h c013 cv _ _ P3 (by decide) (by decide) (by decide) (h.sub _ _) (by decide)
  have c2 : F {0, 2, 3} P2 = {0, 2, 3} :=
    cyc_lemma h c023 cv _ _ P2 (by decide) (by decide) (by decide) (h.sub _ _) (by decide)
  have c1a : F {0, 1, 3} P1 = {0, 1, 3} :=
    cyc_lemma h c013 cv _ _ P1 (by decide) (by decide) (by decide) (h.sub _ _) (by decide)
  have c1b : F {0, 1, 2} P1 = {0, 1, 2} :=
    cyc_lemma h c012 cv _ _ P1 (by decide) (by decide) (by decide) (h.sub _ _) (by decide)
  have e1 : ({0, 1, 2, 3} : Finset Alt).erase 1 = {0, 2, 3} := by decide
  have e2 : ({0, 1, 2, 3} : Finset Alt).erase 2 = {0, 1, 3} := by decide
  have e3 : ({0, 1, 2, 3} : Finset Alt).erase 3 = {0, 1, 2} := by decide
  -- G3: F(P₃) = {0, 1, 3}
  have g3sub : F {0, 1, 2, 3} P3 ⊆ {0, 1, 3} := by
    have := h.binAlpha {0, 1, 2, 3} P3 0 2 (by decide) (by rw [e2, c3]; decide) p3_02
    rwa [e2, c3] at this
  have g3 : F {0, 1, 2, 3} P3 = {0, 1, 3} :=
    cyc_lemma h c013 cv _ _ P3 (by decide) (by decide) (by decide) g3sub (by decide)
  -- G4: F(P₂) ⊆ {0, 2, 3} and F(P₂) ≠ {0}
  have g4sub : F {0, 1, 2, 3} P2 ⊆ {0, 2, 3} := by
    have := h.binAlpha {0, 1, 2, 3} P2 0 1 (by decide) (by rw [e1, c2]; decide) p2_01
    rwa [e1, c2] at this
  have g4ne : F {0, 1, 2, 3} P2 ≠ {0} := by
    intro h0
    have hP : ∀ j : Voter, j ≠ 1 → ∀ x, P3 j x = P2 j x := by decide
    have hk := h.kellySP {0, 1, 2, 3} P2 P3 1 (fun j hj => Equiv.ext (hP j hj))
    rw [g3, h0] at hk
    exact hk (by decide)
  -- G5: F(P₁) ⊆ {0, 1}, and voter 2 (3201) gets P₂ by swapping 2 and 0: a Kelly-improvement in every case
  have g5a : F {0, 1, 2, 3} P1 ⊆ {0, 1, 3} := by
    have := h.binAlpha {0, 1, 2, 3} P1 1 2 (by decide) (by rw [e2, c1a]; decide) p1_12
    rwa [e2, c1a] at this
  have g5b : F {0, 1, 2, 3} P1 ⊆ {0, 1, 2} := by
    have := h.binAlpha {0, 1, 2, 3} P1 1 3 (by decide) (by rw [e3, c1b]; decide) p1_13
    rwa [e3, c1b] at this
  have hP : ∀ j : Voter, j ≠ 2 → ∀ x, P2 j x = P1 j x := by decide
  have hk := h.kellySP {0, 1, 2, 3} P1 P2 2 (fun j hj => Equiv.ext (hP j hj))
  have fin : ∀ Z ∈ ({0, 1, 2, 3} : Finset Alt).powerset, Z ⊆ {0, 2, 3} → Z.Nonempty → Z ≠ {0} →
      ∀ Y ∈ ({0, 1, 2, 3} : Finset Alt).powerset, Y ⊆ {0, 1, 3} → Y ⊆ {0, 1, 2} → Y.Nonempty →
      kellyBetter (P1 2) Z Y := by decide
  exact hk (fin _ (Finset.mem_powerset.2 (h.sub _ _)) g4sub (h.nonempty _ _ (by decide)) g4ne
    _ (Finset.mem_powerset.2 (h.sub _ _)) g5a g5b (h.nonempty _ _ (by decide)))

end KellyBinAlphaGeneral

#print axioms KellyBinAlphaGeneral.no_method
