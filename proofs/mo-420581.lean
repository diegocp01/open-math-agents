import OMAStatements.S_mo_420581

/-!
For each candidate base, ask for logarithms of the entire list as well
as the input. A row passing verification contains a power equal to a
generator. Its base must therefore generate too. To bound the wait we
only charge the time spent by one genuine generator row.
-/

open MeasureTheory OMA.S_mo_420581
open scoped ENNReal

namespace OMA.OrderSearch

variable {K : Type} [Field K] [DecidableEq K]

lemma passes_iff {N : ℕ} {L : List Kˣ} {D : Kˣ → Kˣ → ℕ} {a : Kˣ} :
    passes N L D a = true ↔ ∀ x ∈ L, D a x < N ∧ a ^ D a x = x := by
  simp only [passes, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]

lemma certified [Fintype K] {N : ℕ} (hN : N = Fintype.card K - 1)
    {S : List Kˣ} {b : Kˣ} (hb : b ∈ S) (hord : orderOf b = N)
    {g a : Kˣ} {D : Kˣ → Kˣ → ℕ} {k : ℕ} (h : scan N S g D = some (a, k)) :
    orderOf a = N ∧ k = orderOf g := by
  unfold scan at h
  cases he : S.find? (passes N (g :: S) D) with
  | none => simp [he] at h
  | some c =>
    rw [he, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨ha, hk⟩ := h
    subst a k
    have row := passes_iff.mp (List.find?_some he)
    have powers : c ^ D c b = b := (row b (List.mem_cons_of_mem _ hb)).2
    have hc : orderOf c = N := by
      apply Nat.dvd_antisymm
      · rw [hN, ← Fintype.card_units]
        exact orderOf_dvd_card
      · rw [← hord, ← powers]
        exact orderOf_pow_dvd _
    refine ⟨hc, ?_⟩
    have hg := (row g List.mem_cons_self).2
    calc
      _ = orderOf (c ^ D c g) := by rw [orderOf_pow, hc]
      _ = orderOf g := congrArg orderOf hg

end OMA.OrderSearch

open OMA.OrderSearch

theorem OMA.solution : type_of% @OMA.S_mo_420581.main := by
  intro K _ _ _ N hN S hS g Ω _ μ _ D τ T _ hlog
  obtain ⟨b, hb, hord⟩ := hS
  constructor
  · intro ω t a k h
    obtain ⟨ha, hk⟩ := certified hN hb hord h
    rw [hk]
    exact ⟨ha, ⟨⟨orderOf_pos g, pow_orderOf_eq_one g⟩,
      fun _ hd => orderOf_le_of_pow_eq_one hd.1 hd.2⟩, Iff.rfl⟩
  · let L := (g :: S).toFinset
    have spec := hlog b hb hord
    have hm : ∀ x ∈ L, Measurable (fun ω => (τ b x ω : ℝ≥0∞)) :=
      fun x hx => (spec x (List.mem_toFinset.mp hx)).1
    refine ⟨fun ω => ∑ x ∈ L, τ b x ω, ?_, ?_, ?_⟩
    · simp only [Nat.cast_sum]
      exact Finset.measurable_fun_sum L hm
    · simp only [Nat.cast_sum]
      rw [lintegral_finsetSum L hm]
      have hsum := L.sum_le_card_nsmul
        (fun x => ∫⁻ ω, (τ b x ω : ℝ≥0∞) ∂μ) T
        (fun x hx => (spec x (List.mem_toFinset.mp hx)).2.1)
      rw [nsmul_eq_mul] at hsum
      exact hsum.trans (mul_le_mul_left (Nat.cast_le.mpr (List.toFinset_card_le (g :: S))) T)
    · have hall : ∀ᵐ ω ∂μ, ∀ x ∈ g :: S, 0 < τ b x ω ∧
          ∀ t ≥ τ b x ω, D ω t b x < N ∧ b ^ D ω t b x = x := by
        exact ae_all_iff.mpr fun x => ae_all_iff.mpr fun hx => (spec x hx).2.2
      filter_upwards [hall] with ω hw
      have le (x : Kˣ) (hx : x ∈ g :: S) : τ b x ω ≤ ∑ y ∈ L, τ b y ω :=
        Finset.single_le_sum (f := fun y => τ b y ω) (fun _ _ => Nat.zero_le _)
          (List.mem_toFinset.mpr hx)
      refine ⟨lt_of_lt_of_le (hw g List.mem_cons_self).1 (le g List.mem_cons_self), ?_⟩
      intro t ht
      have hp : passes N (g :: S) (D ω t) b = true :=
        passes_iff.mpr fun x hx => (hw x hx).2 t ((le x hx).trans ht)
      unfold scan
      rw [Option.isSome_map, List.find?_isSome]
      exact ⟨b, hb, hp⟩
