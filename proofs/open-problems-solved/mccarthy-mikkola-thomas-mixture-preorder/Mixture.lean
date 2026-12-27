import Mathlib

/-!
A closed mixture preorder is multi-representable
(open question of McCarthy–Mikkola–Thomas, arXiv 2102.06898).

The mixture space is a convex set `M` of a real vector space `V` (standard embedding).
-/

open Set
open scoped Pointwise

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- `xαz` -/
def mix {M : Set V} (hM : Convex ℝ M) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x z : M) : M :=
  ⟨t • (x : V) + (1 - t) • (z : V),
    hM x.2 z.2 ht0 (by linarith) (by ring)⟩

/-- The weak topology on `M`: the coarsest one making all linear (hence all affine)
functionals continuous. -/
@[reducible] def weakTop (M : Set V) : TopologicalSpace M :=
  TopologicalSpace.induced (fun (x : M) (f : V →ₗ[ℝ] ℝ) => f x) inferInstance

/-- Convex, absorbing-set separation: a cone `C` which cannot be separated from `z`
by a linear functional meets `z + U` for every convex, symmetric, absorbing `U`. -/
lemma meets {E : Type*} [AddCommGroup E] [Module ℝ E]
    (C U : Set E) (hC0 : (0 : E) ∈ C) 
    (hCsmul : ∀ t : ℝ, 0 < t → ∀ a ∈ C, t • a ∈ C) (hCconv : Convex ℝ C)
    (hU : Convex ℝ U) (hU0 : (0 : E) ∈ U) (hUs : ∀ u ∈ U, -u ∈ U)
    (hUa : Absorbent ℝ U) (z : E)
    (hz : ∀ g : E →ₗ[ℝ] ℝ, (∀ c ∈ C, 0 ≤ g c) → 0 ≤ g z) :
    ∃ c ∈ C, ∃ u ∈ U, c = z + u := by
  by_contra h
  set W : Set E := image2 (· + ·) C U with hW
  have hWconv : Convex ℝ W := by
    have : W = C + U := rfl
    rw [this]; exact hCconv.add hU
  have hUW : U ⊆ W := fun u hu => ⟨0, hC0, u, hu, zero_add u⟩
  have hCW : C ⊆ W := fun c hc => ⟨c, hc, 0, hU0, add_zero c⟩
  have hWa : Absorbent ℝ W := hUa.mono hUW
  have hzW : z ∉ W := by
    rintro ⟨c, hc, u, hu, hcu⟩
    refine h ⟨c, hc, -u, hUs u hu, ?_⟩
    have : c + u = z := hcu
    rw [← this]; abel
  have hz1 : 1 ≤ gauge W z :=
    one_le_gauge_of_notMem (hWconv.starConvex (hCW hC0)) (hWa z) hzW
  have hz0 : z ≠ 0 := fun e => hzW (e ▸ hCW hC0)
  let f : E →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton z (1 : ℝ) hz0
  have hf : ∀ x : f.domain, f x ≤ gauge W x := by
    rintro ⟨x, hx⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
    have hft : f ⟨t • z, hx⟩ = t := by
      exact (LinearPMap.mkSpanSingleton'_apply z (1:ℝ) _ t hx).trans (by simp)
    rw [hft]
    show t ≤ gauge W (t • z)
    rcases le_or_gt t 0 with ht | ht
    · exact ht.trans (gauge_nonneg _)
    · rw [gauge_smul_of_nonneg ht.le, smul_eq_mul]
      nlinarith
  obtain ⟨g, hg, hgle⟩ := exists_extension_of_le_sublinear f (gauge W)
    (fun c hc x => by rw [gauge_smul_of_nonneg hc.le, smul_eq_mul])
    (fun x y => gauge_add_le hWconv hWa x y) hf
  have hgz : g z = 1 := by
    have := hg ⟨z, Submodule.mem_span_singleton_self z⟩
    rw [this]; exact LinearPMap.mkSpanSingleton_apply ℝ ℝ hz0 _
  have hgC : ∀ c ∈ C, g c ≤ 0 := by
    intro c hc
    by_contra hpos
    rw [not_le] at hpos
    have h2 : (2 / g c) • c ∈ C := hCsmul _ (div_pos two_pos hpos) c hc
    have h3 := (hgle ((2 / g c) • c)).trans (gauge_le_one_of_mem (hCW h2))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at h3
    linarith
  have := hz (-g) (fun c hc => by simpa using hgC c hc)
  simp [hgz] at this
  linarith

theorem closed_mixture_preorder_multi_representable
    (M : Set V) (hM : Convex ℝ M)
    (R : M → M → Prop) (hrefl : ∀ x, R x x) (htrans : ∀ x y z, R x y → R y z → R x z)
    (hSI : ∀ (t : ℝ) (h0 : 0 < t) (h1 : t < 1) (x y z : M),
      R x y ↔ R (mix hM t h0.le h1.le x z) (mix hM t h0.le h1.le y z))
    (hCl : @IsClosed (M × M) (@instTopologicalSpaceProd M M (weakTop M) (weakTop M))
      {p | R p.1 p.2}) :
    ∃ Φ : Set (V →ₗ[ℝ] ℝ), Φ.Nonempty ∧
      ∀ x y : M, R x y ↔ ∀ u ∈ Φ, u (y : V) ≤ u (x : V) := by
  classical
  refine ⟨{u | ∀ x y : M, R x y → u (y : V) ≤ u (x : V)}, ⟨0, fun _ _ _ => by simp⟩,
    fun x0 y0 => ⟨fun h u hu => hu _ _ h, fun hrep => ?_⟩⟩
  -- the cone lemma: `x - y = l • (x' - y')`, `l > 0`, `x' ≿ y'` implies `x ≿ y`
  have key : ∀ (l : ℝ), 0 < l → ∀ x y x' y' : M,
      (x : V) - y = l • ((x' : V) - y') → R x' y' → R x y := by
    intro l hl x y x' y' he hR
    have hl1 : 0 < 1 + l := by linarith
    have ht0 : 0 < 1 / (1 + l) := by positivity
    have ht1 : 1 / (1 + l) < 1 := by rw [div_lt_one hl1]; linarith
    have hs0 : 0 < l / (1 + l) := by positivity
    have hs1 : l / (1 + l) < 1 := by rw [div_lt_one hl1]; linarith
    have hs : 1 - l / (1 + l) = 1 / (1 + l) := by field_simp; ring
    have ht : 1 - 1 / (1 + l) = l / (1 + l) := by field_simp; ring
    have h1 := (hSI _ hs0 hs1 x' y' y).1 hR
    have e1 : mix hM _ hs0.le hs1.le y' y = mix hM _ ht0.le ht1.le y y' := by
      apply Subtype.ext
      simp only [mix, hs, ht]; abel
    have e2 : mix hM _ hs0.le hs1.le x' y = mix hM _ ht0.le ht1.le x y' := by
      apply Subtype.ext
      simp only [mix, hs, ht]
      have hx : (x : V) = y + l • ((x' : V) - y') := by rw [← he]; abel
      rw [hx]; match_scalars <;> field_simp <;> ring
    rw [e1, e2] at h1
    exact (hSI _ ht0 ht1 x y y').2 h1
  have mixR : ∀ (t : ℝ) (h0 : 0 < t) (h1 : t < 1) (a b c d : M), R a b → R c d →
      R (mix hM t h0.le h1.le a c) (mix hM t h0.le h1.le b d) := by
    intro t h0 h1 a b c d hab hcd
    refine htrans _ _ _ ((hSI t h0 h1 a b c).1 hab) ?_
    have h0' : 0 < 1 - t := by linarith
    have h1' : 1 - t < 1 := by linarith
    have := (hSI (1 - t) h0' h1' c d b).1 hcd
    have sw : ∀ p : M, mix hM (1 - t) h0'.le h1'.le p b = mix hM t h0.le h1.le b p := by
      intro p; apply Subtype.ext
      simp only [mix, sub_sub_cancel]; abel
    rwa [sw, sw] at this
  -- work in the linear span of `M - w`
  set w : M := x0
  set N : Set V := (fun m : V => m - w) '' M with hN
  set E : Submodule ℝ V := Submodule.span ℝ N with hE
  have memN : ∀ m : M, (m : V) - w ∈ N := fun m => ⟨m, m.2, rfl⟩
  have memE : ∀ a b : M, (a : V) - b ∈ E := by
    intro a b
    have h := E.sub_mem (Submodule.subset_span (memN a)) (Submodule.subset_span (memN b))
    simpa using h
  let C : Set E := {c | ∃ l : ℝ, 0 < l ∧ ∃ a b : M, R a b ∧ (c : V) = l • ((a : V) - b)}
  have hC0 : (0 : E) ∈ C := ⟨1, one_pos, w, w, hrefl w, by simp⟩
  have hCsmul : ∀ t : ℝ, 0 < t → ∀ c ∈ C, t • c ∈ C := by
    rintro t ht c ⟨l, hl, a, b, hab, hc⟩
    exact ⟨t * l, mul_pos ht hl, a, b, hab, by simp [hc, mul_smul]⟩
  have hCadd : ∀ c ∈ C, ∀ d ∈ C, c + d ∈ C := by
    rintro c ⟨l, hl, a, b, hab, hc⟩ d ⟨k, hk, a', b', hab', hd⟩
    have hs : 0 < l + k := by linarith
    have ht0 : 0 < l / (l + k) := by positivity
    have ht1 : l / (l + k) < 1 := by rw [div_lt_one hs]; linarith
    refine ⟨l + k, hs, _, _, mixR _ ht0 ht1 a b a' b' hab hab', ?_⟩
    have e : 1 - l / (l + k) = k / (l + k) := by field_simp; ring
    simp only [Submodule.coe_add, hc, hd, mix, e]
    match_scalars <;> field_simp
  have hCconv : Convex ℝ C := by
    intro c hc d hd s t hs ht hst
    rcases hs.eq_or_lt with h | hs
    · subst h; rw [zero_add] at hst; subst hst; simpa using hd
    rcases ht.eq_or_lt with h | ht
    · subst h; rw [add_zero] at hst; subst hst; simpa using hc
    exact hCadd _ (hCsmul s hs c hc) _ (hCsmul t ht d hd)
  -- the small convex pieces of `M - w`
  let ι := Finset (V →ₗ[ℝ] ℝ) × ℕ
  let ε : ι → ℝ := fun i => 1 / (i.2 + 1)
  have hε : ∀ i, 0 < ε i := fun i => by positivity
  let Ni : ι → Set E := fun i => {a | (a : V) + w ∈ M ∧ ∀ f ∈ i.1, |f (a : V)| ≤ ε i}
  have hNconv : ∀ i, Convex ℝ (Ni i) := by
    rintro i a ⟨ha, ha'⟩ b ⟨hb, hb'⟩ s t hs ht hst
    constructor
    · have := hM ha hb hs ht hst
      have e : s • ((a : V) + w) + t • ((b : V) + w) = ((s • a + t • b : E) : V) + w := by
        have : (w : V) = s • (w : V) + t • (w : V) := by rw [← add_smul, hst, one_smul]
        conv_rhs => rw [this]
        push_cast; module
      rwa [e] at this
    · intro f hf
      have : f ((s • a + t • b : E) : V) = s * f a + t * f b := by
        push_cast; simp
      rw [this]
      calc |s * f a + t * f b| ≤ |s * f a| + |t * f b| := abs_add_le _ _
        _ = s * |f a| + t * |f b| := by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
        _ ≤ s * ε i + t * ε i := by
            gcongr
            · exact ha' f hf
            · exact hb' f hf
        _ = ε i := by rw [← add_mul, hst, one_mul]
  have hN0 : ∀ i, (0 : E) ∈ Ni i := fun i => ⟨by simp, fun f _ => by simpa using (hε i).le⟩
  -- `N i` absorbs `M - w`
  have small : ∀ i, ∀ m : M, ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 ≤ t → t ≤ r →
      (⟨t • ((m : V) - w), E.smul_mem t (memE m w)⟩ : E) ∈ Ni i := by
    intro i m
    set K : ℝ := ∑ f ∈ i.1, |f ((m : V) - w)| with hK
    have hK0 : 0 ≤ K := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    refine ⟨min 1 (ε i / (K + 1)), lt_min one_pos (div_pos (hε i) (by linarith)), ?_⟩
    intro t ht htr
    have ht1 : t ≤ 1 := htr.trans (min_le_left _ _)
    constructor
    · have := hM m.2 w.2 ht (by linarith : 0 ≤ 1 - t) (by ring)
      have e : t • (m : V) + (1 - t) • (w : V) = t • ((m : V) - w) + w := by module
      rwa [e] at this
    · intro f hf
      have h1 : |f ((m : V) - w)| ≤ K :=
        Finset.single_le_sum (f := fun f : V →ₗ[ℝ] ℝ => |f ((m : V) - w)|)
          (fun _ _ => abs_nonneg _) hf
      show |f (t • ((m : V) - w))| ≤ ε i
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg ht]
      calc t * |f ((m : V) - w)| ≤ (ε i / (K + 1)) * (K + 1) :=
            mul_le_mul (htr.trans (min_le_right _ _)) (by linarith) (abs_nonneg _)
              (div_nonneg (hε i).le (by linarith))
        _ = ε i := div_mul_cancel₀ _ (by linarith)
  let U : ι → Set E := fun i => Ni i - Ni i
  have hUconv : ∀ i, Convex ℝ (U i) := fun i => (hNconv i).sub (hNconv i)
  have hU0 : ∀ i, (0 : E) ∈ U i := fun i => ⟨0, hN0 i, 0, hN0 i, sub_zero 0⟩
  have hUs : ∀ i, ∀ u ∈ U i, -u ∈ U i := by
    rintro i u ⟨a, ha, b, hb, rfl⟩
    exact ⟨b, hb, a, ha, (neg_sub a b).symm⟩
  -- every vector of `E` has a small multiple in `U i`
  have abs' : ∀ i, ∀ v : E, ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 ≤ t → t ≤ r → t • v ∈ U i := by
    intro i
    rintro ⟨v, hv⟩
    induction hv using Submodule.span_induction with
    | mem n hn =>
      obtain ⟨m, hm, rfl⟩ := hn
      obtain ⟨r, hr, h⟩ := small i ⟨m, hm⟩
      refine ⟨r, hr, fun t ht htr => ⟨_, h t ht htr, 0, hN0 i, ?_⟩⟩
      exact sub_zero _
    | zero =>
      exact ⟨1, one_pos, fun t _ _ => by
        have : t • (⟨0, E.zero_mem⟩ : E) = 0 := smul_zero t
        rw [this]; exact hU0 i⟩
    | add a b ha hb iha ihb =>
      obtain ⟨r, hr, h⟩ := iha
      obtain ⟨s, hs, h'⟩ := ihb
      refine ⟨min r s / 2, by positivity, fun t ht htr => ?_⟩
      have h2 : 2 * t ≤ min r s := by linarith
      have A := h (2 * t) (by linarith) (h2.trans (min_le_left _ _))
      have B := h' (2 * t) (by linarith) (h2.trans (min_le_right _ _))
      have := hUconv i A B (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)
      convert this using 1
      apply Subtype.ext
      push_cast; module
    | smul c a ha iha =>
      obtain ⟨r, hr, h⟩ := iha
      have hc : 0 < |c| + 1 := by positivity
      refine ⟨r / (|c| + 1), div_pos hr hc, fun t ht htr => ?_⟩
      have h2 : t * |c| ≤ r := by
        rw [le_div_iff₀ hc] at htr
        nlinarith
      have A := h (t * |c|) (mul_nonneg ht (abs_nonneg _)) h2
      rcases le_total 0 c with hc0 | hc0
      · convert A using 1
        apply Subtype.ext
        push_cast
        rw [abs_of_nonneg hc0, mul_smul]
      · convert hUs i _ A using 1
        apply Subtype.ext
        push_cast
        rw [abs_of_nonpos hc0]; module
  have hUa : ∀ i, Absorbent ℝ (U i) := by
    intro i
    intro v
    obtain ⟨r, hr, h⟩ := abs' i v
    refine absorbs_iff_norm.2 ⟨1 / r, fun c hc => ?_⟩
    have hc0 : 0 < |c| := lt_of_lt_of_le (one_div_pos.2 hr) hc
    have hcr : |c|⁻¹ ≤ r := by
      rw [inv_le_comm₀ hc0 hr, ← one_div]; exact hc
    have hm := h _ (inv_nonneg.2 hc0.le) hcr
    have hm' : c⁻¹ • v ∈ U i := by
      rcases le_total 0 c with h0 | h0
      · rwa [abs_of_nonneg h0] at hm
      · rw [abs_of_nonpos h0, inv_neg, neg_smul] at hm
        simpa using hUs i _ hm
    rintro x rfl
    exact ⟨_, hm', smul_inv_smul₀ (abs_pos.1 hc0) x⟩
  -- the target vector cannot be separated from `C`
  set z : E := ⟨(x0 : V) - y0, memE x0 y0⟩ with hzdef
  have hz : ∀ g : E →ₗ[ℝ] ℝ, (∀ c ∈ C, 0 ≤ g c) → 0 ≤ g z := by
    intro g hg
    obtain ⟨G, hG⟩ := g.exists_extend
    have hGg : ∀ e : E, G e = g e := fun e => LinearMap.congr_fun hG e
    have hGm : G ∈ {u : V →ₗ[ℝ] ℝ | ∀ x y : M, R x y → u (y : V) ≤ u (x : V)} := by
      intro a b hab
      have hc : (⟨(a : V) - b, memE a b⟩ : E) ∈ C := ⟨1, one_pos, a, b, hab, by simp⟩
      have := hg _ hc
      rw [← hGg] at this
      simp only [map_sub] at this
      linarith
    have := hrep G hGm
    rw [← hGg]
    simp only [hzdef, map_sub]
    linarith
  have approx : ∀ i, ∃ c ∈ C, ∃ a ∈ Ni i, ∃ b ∈ Ni i, c = z + (a - b) := by
    intro i
    obtain ⟨c, hc, u, ⟨a, ha, b, hb, hab⟩, h⟩ :=
      meets C (U i) hC0 hCsmul hCconv (hUconv i) (hU0 i) (hUs i) (hUa i) z hz
    exact ⟨c, hc, a, ha, b, hb, by rw [h, ← hab]⟩
  choose c hc a ha b hb hcab using approx
  -- the net in the graph
  have half0 : (0:ℝ) < 1/2 := by norm_num
  have half1 : (1/2:ℝ) < 1 := by norm_num
  let P : ι → M := fun i => mix hM (1/2) half0.le half1.le x0 ⟨(a i : V) + w, (ha i).1⟩
  let Q : ι → M := fun i => mix hM (1/2) half0.le half1.le y0 ⟨(b i : V) + w, (hb i).1⟩
  have hPQ : ∀ i, R (P i) (Q i) := by
    intro i
    obtain ⟨l, hl, p, q, hpq, he⟩ := hc i
    refine key (l / 2) (by linarith) _ _ p q ?_ hpq
    have he' : (c i : V) = ((x0 : V) - y0) + ((a i : V) - b i) := by
      rw [hcab i]; push_cast; rfl
    have : (P i : V) - Q i = (1/2 : ℝ) • (c i : V) := by
      simp only [P, Q, mix, he']; module
    rw [this, he]; module
  have lim : ∀ (m0 : M) (d : ι → E) (hd : ∀ i, d i ∈ Ni i),
      @Filter.Tendsto ι M
        (fun i => mix hM (1/2) half0.le half1.le m0 ⟨(d i : V) + w, (hd i).1⟩)
        Filter.atTop (@nhds M (weakTop M) (mix hM (1/2) half0.le half1.le m0 w)) := by
    intro m0 d hd
    rw [nhds_induced, Filter.tendsto_comap_iff, tendsto_pi_nhds]
    intro f
    have h0 : Filter.Tendsto (fun i => f (d i : V)) Filter.atTop (nhds 0) := by
      refine Metric.tendsto_atTop.2 (fun δ hδ => ?_)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      refine ⟨({f}, n), fun i hi => ?_⟩
      have hf : f ∈ i.1 := hi.1 (Finset.mem_singleton_self f)
      have hni : n ≤ i.2 := hi.2
      have h1 := (hd i).2 f hf
      have h2 : ε i ≤ 1 / ((n:ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact_mod_cast Nat.add_le_add_right hni 1
      rw [Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt (h1.trans h2) hn
    have := (h0.const_mul (1/2)).add_const (f ((mix hM (1/2) half0.le half1.le m0 w : M) : V))
    rw [mul_zero, zero_add] at this
    refine this.congr (fun i => ?_)
    simp only [Function.comp, mix, map_add, map_smul, smul_eq_mul]
    ring
  have hlim : R (mix hM (1/2) half0.le half1.le x0 w) (mix hM (1/2) half0.le half1.le y0 w) := by
    let := weakTop M
    have h := (lim x0 a ha).prodMk_nhds (lim y0 b hb)
    exact hCl.mem_of_tendsto h (Filter.Eventually.of_forall hPQ)
  exact (hSI _ half0 half1 x0 y0 w).2 hlim

/-- The converse (Theorem 2.5 of the paper), giving `Cl ↔ MR`. -/
theorem multi_representable_closed (M : Set V) (R : M → M → Prop) (Φ : Set (V →ₗ[ℝ] ℝ))
    (h : ∀ x y : M, R x y ↔ ∀ u ∈ Φ, u (y : V) ≤ u (x : V)) :
    @IsClosed (M × M) (@instTopologicalSpaceProd M M (weakTop M) (weakTop M))
      {p | R p.1 p.2} := by
  let := weakTop M
  have hc : ∀ u : V →ₗ[ℝ] ℝ, Continuous (fun x : M => u x) := by
    intro u
    have h1 : Continuous (fun (x : M) (f : V →ₗ[ℝ] ℝ) => f x) := continuous_induced_dom
    exact (continuous_apply u).comp h1
  have e : {p : M × M | R p.1 p.2} = ⋂ u ∈ Φ, {p : M × M | u (p.2 : V) ≤ u (p.1 : V)} := by
    ext p; simp [h]
  rw [e]
  exact isClosed_biInter fun u _ =>
    isClosed_le ((hc u).comp continuous_snd) ((hc u).comp continuous_fst)

#print axioms closed_mixture_preorder_multi_representable
#print axioms multi_representable_closed
