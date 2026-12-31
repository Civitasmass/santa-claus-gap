module

public import SantaClausGap.Stops
public import Mathlib.Data.Finset.Sort

/-! The two elevated prices and the finite sequence of linear stops. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace SantaClausGap.V3
open State

def d : ℝ := (5 * Real.sqrt 205 - 41) / 246
def R : ℝ := 3 + d
def s : ℝ := 1 / d
def δ : ℝ := 1 - 6 * d
def H : ℝ := 13 / (2 + d)
def L : ℝ := 6 + δ - H
def k : ℝ := 6 + L / d
def K₁ : ℝ := 6 + L
def u₀ : ℝ := 431 / 500
def u₁ : ℝ := 173 / 200
def u₂ : ℝ := 179 / 200
def γ : ℝ := 9 / 500
def τ : ℝ := 53 / 400

theorem d_eq : 123 * d ^ 2 + 41 * d - 7 = 0 := by
  unfold d
  linarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 205 by norm_num)]

theorem d_bounds : (124345956570 : ℝ) / 10 ^ 12 < d ∧ d < (124345956571 : ℝ) / 10 ^ 12 := by
  unfold d
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 205 by norm_num)
  constructor <;> by_contra! hn <;> nlinarith [Real.sqrt_nonneg 205]

theorem R_lt : R < 3124345956571 / 10 ^ 12 := by unfold R; linarith [d_bounds.2]
theorem R_lt_decimal : R < 3124346 / 1000000 := by linarith [R_lt]
theorem R_lt_25_8 : R < 25 / 8 := by linarith [R_lt]
theorem R_lt_319_102 : R < 319 / 102 := by linarith [R_lt]
theorem d_pos : 0 < d := by linarith [d_bounds.1]
theorem d_lt_tau : d < τ := by unfold τ; linarith [d_bounds.2]
theorem tau_lt_sixth : τ < 1 / 6 := by norm_num [τ]
theorem sd : s * d = 1 := div_mul_cancel₀ _ d_pos.ne'
theorem H_eq : H * (2 + d) = 13 := div_mul_cancel₀ _ (by linarith [d_pos])
theorem coupled : (s - 6) * d = δ ∧ H - 6 + L = δ ∧ 2 * H + H * d = 13 ∧
    6 * (R - 1) = 13 - δ ∧ (k - 6) * d = L ∧ K₁ = 6 + L := by
  have hk : (k - 6) * d = L := by
    rw [k,add_sub_cancel_left,div_mul_cancel₀ _ d_pos.ne']
  refine ⟨?_,?_,?_,?_,hk,rfl⟩ <;> linarith only [sd,H_eq,show L = 6 + δ - H from rfl,
    show δ = 1 - 6 * d from rfl,show R = 3 + d from rfl]

theorem peak_eq : 5 * H + s * (1 + L / 3) = 39 := by
  apply mul_right_cancel₀ d_pos.ne'
  have h : 5 * H * d + (1 + L / 3) = 39 * d := by
    apply mul_right_cancel₀ (show (2 + d) ≠ 0 by linarith [d_pos])
    unfold L δ
    linarith only [H_eq,congrArg (fun x : ℝ => x * d) H_eq,d_eq]
  linarith only [h,sd,congrArg (fun x : ℝ => x * L) sd]

theorem s_bounds : 8 < s ∧ s < 80421 / 10000 := by
  unfold s
  rw [lt_div_iff₀ d_pos,div_lt_iff₀ d_pos]
  constructor <;> linarith [d_bounds.1,d_bounds.2]

theorem H_bounds : 61195 / 10000 < H ∧ H < 611954 / 100000 := by
  have hp : 0 < 2 + d := by linarith [d_pos]
  unfold H
  rw [lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> linarith [d_bounds.1,d_bounds.2]

theorem δ_bounds : 2539 / 10000 < δ ∧ δ < 25393 / 100000 := by
  unfold δ
  constructor <;> linarith [d_bounds.1,d_bounds.2]

theorem L_bounds : 134 / 1000 < L ∧ L < 135 / 1000 := by
  unfold L
  constructor <;> linarith [H_bounds.1,H_bounds.2,δ_bounds.1,δ_bounds.2]

theorem k_bounds : 7 < k ∧ k < 71 / 10 := by
  have hk := coupled.2.2.2.2.1
  constructor
  · apply lt_of_mul_lt_mul_right _ d_pos.le
    linarith [d_bounds.2,L_bounds.1]
  apply lt_of_mul_lt_mul_right _ d_pos.le
  linarith [d_bounds.1,L_bounds.2]

def g0Price (u : ℝ) : ℝ := min (s * u) (min (6 * u + δ) H)
def gPrice (u : ℝ) : ℝ :=
  if u₀ ≤ u ∧ u ≤ u₂ then 6 * max u₀ (u - γ / 6) + δ else g0Price u
def hPrice (u : ℝ) : ℝ := min (k * u) (6 * u + L)
def linPrice (t u : ℝ) : ℝ := 13 * u / (2 + t)

variable {t u : ℝ}

theorem g0Price_mono : Monotone g0Price := by
  intro x y h
  exact min_le_min (mul_le_mul_of_nonneg_left h (by linarith [s_bounds.1]))
    (min_le_min (by linarith) le_rfl)

theorem gPrice_le_g0Price (hu : 0 ≤ u) : gPrice u ≤ g0Price u := by
  unfold gPrice
  split
  · rename_i h
    have hm : max u₀ (u - γ / 6) ≤ u := max_le h.1 (by unfold γ; linarith)
    obtain ⟨h0,h2⟩ := h
    unfold u₀ at h0
    unfold u₂ at h2
    have hs := mul_le_mul_of_nonneg_right s_bounds.1.le hu
    exact le_min (by linarith [δ_bounds.2])
      (le_min (by linarith) (by linarith [δ_bounds.2,H_bounds.1]))
  exact le_rfl

theorem gPrice_mono : Monotone gPrice := by
  intro x y h
  by_cases hy : u₀ ≤ y ∧ y ≤ u₂
  · unfold gPrice
    rw [ite_eq_left hy]
    split
    · have hm := max_le_max (le_refl u₀) (show x - γ / 6 ≤ y - γ / 6 by linarith)
      linarith
    · rename_i hx
      have h' : x ≤ u₀ := le_of_not_ge fun hn => hx ⟨hn,h.trans hy.2⟩
      exact (min_le_right _ _).trans ((min_le_left _ _).trans
        (by linarith [le_max_left u₀ (y - γ / 6)]))
  have he : gPrice y = g0Price y := by rw [gPrice,ite_eq_right hy]
  rw [he]
  apply le_trans _ (g0Price_mono h)
  by_cases hx : 0 ≤ x
  · exact gPrice_le_g0Price hx
  rw [gPrice,ite_eq_right (fun h' => hx (le_trans (by norm_num [u₀]) h'.1))]

theorem hPrice_mono : Monotone hPrice := by
  intro x y h
  exact min_le_min (mul_le_mul_of_nonneg_left h (by linarith [k_bounds.1])) (by linarith)

theorem linPrice_mono (ht : 0 ≤ t) : Monotone (linPrice t) := by
  intro x y h
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

theorem gPrice_band (hu : u₀ ≤ u ∧ u ≤ u₂) :
    6 * u₀ + δ ≤ gPrice u ∧ δ - γ ≤ gPrice u - 6 * u := by
  rw [gPrice,ite_eq_left hu]
  constructor <;> linarith [le_max_left u₀ (u - γ / 6),le_max_right u₀ (u - γ / 6)]

theorem gPrice_discount (hu : u₁ ≤ u ∧ u ≤ u₂) : gPrice u = 6 * u + δ - γ := by
  have hm : u₀ ≤ u - γ / 6 := by unfold u₀ γ; linarith [show 173 / 200 ≤ u from hu.1]
  rw [gPrice,ite_eq_left ⟨(show u₀ ≤ u₁ by norm_num [u₀,u₁]).trans hu.1,hu.2⟩,max_eq_right hm]
  ring

theorem gPrice_ge_H (hu : 0 ≤ u) (hu' : u ≤ 1) : H * u ≤ gPrice u := by
  have hh := mul_le_mul_of_nonneg_left hu' (show 0 ≤ H - 6 by linarith [H_bounds.1])
  by_cases h : u₀ ≤ u ∧ u ≤ u₂
  · have he := (gPrice_band h).2
    unfold γ at he
    linarith only [hh,he,H_bounds.2,δ_bounds.1]
  rw [gPrice,ite_eq_right h]
  exact le_min (mul_le_mul_of_nonneg_right (by linarith [s_bounds.1,H_bounds.2]) hu)
    (le_min (by linarith [H_bounds.2,δ_bounds.1])
      (by linarith [mul_le_mul_of_nonneg_left hu' (show 0 ≤ H by linarith [H_bounds.1])]))

theorem hPrice_ge_H (hu : 0 ≤ u) (hu' : u ≤ 1) : H * u ≤ hPrice u := by
  have hh := mul_le_mul_of_nonneg_left hu' (show 0 ≤ H - 6 by linarith [H_bounds.1])
  exact le_min (mul_le_mul_of_nonneg_right (by linarith [k_bounds.1,H_bounds.2]) hu)
    (by linarith [H_bounds.2,L_bounds.1])

theorem linPrice_ge {r : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) (hr : t ≤ r) :
    13 / (2 + r) * u ≤ linPrice t u := by
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)

theorem linPrice_ge_H (hu : 0 ≤ u) (ht : 0 ≤ t) (hd : t ≤ d) : H * u ≤ linPrice t u :=
  linPrice_ge hu ht hd

theorem gPrice_lower (hu : 0 ≤ u) (hu' : u ≤ 1) : 6 * u ≤ gPrice u :=
  (mul_le_mul_of_nonneg_right (by linarith [H_bounds.1]) hu).trans (gPrice_ge_H hu hu')
theorem hPrice_lower (hu : 0 ≤ u) : 6 * u ≤ hPrice u :=
  le_min (mul_le_mul_of_nonneg_right (by linarith [k_bounds.1]) hu) (by linarith [L_bounds.1])
theorem linPrice_lower (hu : 0 ≤ u) (ht : 0 ≤ t) (ht' : t ≤ 1 / 6) : 6 * u ≤ linPrice t u := by
  have h := linPrice_ge hu ht ht'
  norm_num at h
  exact h

theorem linPrice_ge_tau (hu : 0 ≤ u) (ht : 0 ≤ t) (ht' : t ≤ τ) :
    13 / (2 + τ) * u ≤ linPrice t u := linPrice_ge hu ht ht'
theorem tau_rate_le_H : 13 / (2 + τ) ≤ H :=
  div_le_div_of_nonneg_left (by norm_num) (by linarith [d_pos]) (by linarith [d_lt_tau])
theorem gPrice_ge_tau_of_le_one (hu : 0 ≤ u) (hu' : u ≤ 1) : 13 / (2 + τ) * u ≤ gPrice u :=
  (mul_le_mul_of_nonneg_right tau_rate_le_H hu).trans (gPrice_ge_H hu hu')
theorem hPrice_ge_tau_of_le_one (hu : 0 ≤ u) (hu' : u ≤ 1) : 13 / (2 + τ) * u ≤ hPrice u :=
  (mul_le_mul_of_nonneg_right tau_rate_le_H hu).trans (hPrice_ge_H hu hu')

/-- For nonnegative values the cap is the only obstruction at the first price. -/
theorem gPrice_ge_tau_iff (hu : 0 ≤ u) :
    13 / (2 + τ) * u ≤ gPrice u ↔ 13 / (2 + τ) * u ≤ H := by
  constructor
  · intro he
    exact he.trans ((gPrice_le_g0Price hu).trans ((min_le_right _ _).trans (min_le_right _ _)))
  intro he
  rcases le_total u 1 with h|h
  · exact gPrice_ge_tau_of_le_one hu h
  have h1 := gPrice_ge_H (by norm_num : (0 : ℝ) ≤ 1) le_rfl
  rw [mul_one] at h1
  exact he.trans (h1.trans (gPrice_mono h))

/-- At the second price the obstruction is the affine branch. -/
theorem hPrice_ge_tau_iff (hu : 0 ≤ u) :
    13 / (2 + τ) * u ≤ hPrice u ↔ (13 / (2 + τ) - 6) * u ≤ L := by
  have hk := mul_le_mul_of_nonneg_right
    (show 13 / (2 + τ) ≤ k by linarith [tau_rate_le_H,H_bounds.2,k_bounds.1]) hu
  rw [hPrice,le_min_iff,and_iff_right hk]
  constructor <;> intro h <;> linarith

/-- The elevated prices cannot satisfy the linear lower bound on all nonnegative reals. -/
theorem tau_counterexample :
    gPrice 2 < 13 / (2 + τ) * 2 ∧ hPrice 2 < 13 / (2 + τ) * 2 := by
  unfold τ
  constructor
  · have hg : gPrice 2 ≤ H := (gPrice_le_g0Price (by norm_num)).trans
      ((min_le_right _ _).trans (min_le_right _ _))
    linarith [H_bounds.2]
  exact (min_le_right _ _).trans_lt (by linarith [L_bounds.2])

private theorem excess {a b : ℝ} (ha : 6 ≤ a) (he : (a - 6) * d = b) :
    b / d * min u d ≤ min (a * u) (6 * u + b) - 6 * u := by
  have h : b / d = a - 6 := (div_eq_iff d_pos.ne').mpr he.symm
  rw [h,le_sub_iff_add_le]
  have hn : 0 ≤ a - 6 := by linarith
  exact le_min (by linarith [mul_le_mul_of_nonneg_left (min_le_left u d) hn])
    (by linarith [mul_le_mul_of_nonneg_left (min_le_right u d) hn])

theorem gPrice_excess (hb : ¬(u₀ ≤ u ∧ u ≤ u₂)) (hh : gPrice u < H) (_hu : 0 ≤ u) :
    δ / d * min u d ≤ gPrice u - 6 * u := by
  rw [gPrice,ite_eq_right hb,g0Price,← min_assoc] at hh ⊢
  rw [min_eq_left (lt_of_not_ge (fun hn => hh.ne (min_eq_right hn))).le]
  exact excess (by linarith [s_bounds.1]) coupled.1

theorem hPrice_excess (_hu : 0 ≤ u) : L / d * min u d ≤ hPrice u - 6 * u :=
  excess (by linarith [k_bounds.1]) coupled.2.2.2.2.1

theorem linPrice_zero_excess (_hu : 0 ≤ u) : linPrice 0 u - 6 * u = (1 / 2) * u := by
  unfold linPrice
  ring

variable {P I : Type*} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]
  {inst : Instance P I} {a b c i j x y : I} {S T K D : Finset I}
  {A B C : State inst} {v w u z : Bundle inst 1} {Q : Finset P} {q : P}
  {φ : I → ℝ} {n : ℕ}

abbrev g (inst : Instance P I) (i : I) := gPrice (inst.val i)
abbrev h (inst : Instance P I) (i : I) := hPrice (inst.val i)
abbrev lin (t : ℝ) (inst : Instance P I) (i : I) := linPrice t (inst.val i)

theorem lin_sixth (inst : Instance P I) : lin (1 / 6) inst = f rationalParams inst := by
  funext i
  unfold lin linPrice f fPrice
  ring

theorem g_s (inst : Instance P I) (i : I) : g inst i ≤ s * inst.val i :=
  (gPrice_le_g0Price (inst.val_nonneg i)).trans (min_le_left _ _)

theorem g_δ (inst : Instance P I) (i : I) : g inst i ≤ 6 * inst.val i + δ :=
  (gPrice_le_g0Price (inst.val_nonneg i)).trans ((min_le_right _ _).trans (min_le_left _ _))

theorem g_H (inst : Instance P I) (i : I) : g inst i ≤ H :=
  (gPrice_le_g0Price (inst.val_nonneg i)).trans ((min_le_right _ _).trans (min_le_right _ _))

theorem h_k (inst : Instance P I) (i : I) : h inst i ≤ k * inst.val i := min_le_left _ _
theorem h_L (inst : Instance P I) (i : I) : h inst i ≤ 6 * inst.val i + L := min_le_right _ _
theorem h_cap (hu : inst.val i < 1) : h inst i ≤ K₁ := by
  unfold K₁
  linarith only [h_L inst i,hu]

theorem gNN (inst : Instance P I) : NN (g inst) := by
  intro i
  have h0 : 0 ≤ gPrice 0 := by linarith [gPrice_lower le_rfl (by norm_num)]
  exact h0.trans (gPrice_mono (inst.val_nonneg i))
theorem hNN (inst : Instance P I) : NN (h inst) :=
  fun i => (mul_nonneg (by norm_num) (inst.val_nonneg i)).trans (hPrice_lower (inst.val_nonneg i))

theorem gSlope (inst : Instance P I) (S : Finset I) :
    mass (g inst) S ≤ s * mass inst.val S := mass_scale fun i _ => g_s inst i
theorem gAffine (inst : Instance P I) (S : Finset I) :
    mass (g inst) S ≤ 6 * mass inst.val S + S.card * δ := mass_affine fun i _ => g_δ inst i
theorem hAffine (inst : Instance P I) (S : Finset I) :
    mass (h inst) S ≤ 6 * mass inst.val S + S.card * L := mass_affine fun i _ => h_L inst i

/-! Rational majorants suffice for the estimates away from the two sharp comparisons. -/

private theorem gScale (inst : Instance P I) (S : Finset I) :
    mass (g inst) S ≤ 161 / 20 * mass inst.val S :=
  (gSlope inst S).trans (mul_le_mul_of_nonneg_right (by linarith [s_bounds.2])
    ((valNN inst).nonneg S))
private theorem hScale (inst : Instance P I) (S : Finset I) :
    mass (h inst) S ≤ 71 / 10 * mass inst.val S :=
  mass_scale fun i _ => (h_k inst i).trans (mul_le_mul_of_nonneg_right k_bounds.2.le
    (inst.val_nonneg i))

private theorem affine_card {e : ℝ} (ha : mass φ S ≤ 6 * mass inst.val S + S.card * e)
    (he : 0 ≤ e) (hc : S.card ≤ n) : mass φ S ≤ 6 * mass inst.val S + n * e :=
  ha.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) he))

private theorem gAff {S : Finset I} (inst : Instance P I) (hc : S.card ≤ n) :
    mass (g inst) S ≤ 6 * mass inst.val S + n * δ :=
  affine_card (gAffine _ _) (by linarith [δ_bounds.1]) hc
private theorem hAff {S : Finset I} (inst : Instance P I) (hc : S.card ≤ n) :
    mass (h inst) S ≤ 6 * mass inst.val S + n * L :=
  affine_card (hAffine _ _) (by linarith [L_bounds.1]) hc

omit [Fintype I] [DecidableEq I] in
private theorem cap_card {r : ℝ} (hr : 0 ≤ r) (hc : S.card ≤ n)
    (hf : ∀ i ∈ S, φ i ≤ r) : mass φ S ≤ n * r :=
  (mass_const hf).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hr)

private theorem gCap (inst : Instance P I) (hc : S.card ≤ n) :
    mass (g inst) S ≤ n * H :=
  cap_card (by linarith [H_bounds.1]) hc fun i _ => g_H inst i

private theorem gLarge (hc : 3 ≤ v.items.card) : mass (g inst) v.items ≤ 49 / 5 := by
  by_cases hr : 6 ≤ v.items.card
  · have hv := v.value_le_size (by decide : 2 ≤ 6) hr
    norm_num at hv
    linarith only [hv,gScale inst v.items]
  by_cases h3 : v.items.card = 3
  · have hv := v.value_le_size (by decide : 2 ≤ 3) hc
    have hg := gAff inst h3.le
    norm_num at hv hg
    linarith only [hv,hg,δ_bounds.2]
  have hv := v.value_le_size (by decide : 2 ≤ 4) (by omega)
  have hg := gAff inst (show v.items.card ≤ 5 by omega)
  norm_num at hv hg
  linarith only [hv,hg,δ_bounds.2]

private theorem hLarge (hc : 3 ≤ v.items.card) : mass (h inst) v.items ≤ 19 / 2 := by
  by_cases hr : 5 ≤ v.items.card
  · have hv := v.value_le_size (by decide : 2 ≤ 5) hr
    norm_num at hv
    linarith only [hv,hScale inst v.items]
  by_cases h3 : v.items.card = 3
  · have hv := v.value_le_size (by decide : 2 ≤ 3) hc
    have hg := hAff inst h3.le
    norm_num at hv hg
    linarith only [hv,hg,L_bounds.2]
  have hv := v.value_le_size (by decide : 2 ≤ 4) (by omega)
  have hg := hAff inst (show v.items.card ≤ 4 by omega)
  norm_num at hv hg
  linarith only [hv,hg,L_bounds.2]

private theorem gBound (v : Bundle inst 1) : mass (g inst) v.items ≤ 2 * H := by
  by_cases hc : 3 ≤ v.items.card
  · linarith only [gLarge hc,H_bounds.1]
  simpa using gCap inst (show v.items.card ≤ 2 by omega)

theorem gRates (inst : Instance P I) : Rates inst (g inst) :=
  ⟨gNN inst,fun i _ => (g_H inst i).trans (by linarith [H_bounds.2]),
    fun v _ => (gBound v).trans (by linarith [H_bounds.2])⟩

theorem hRates (inst : Instance P I) : Rates inst (h inst) := by
  refine ⟨hNN inst,fun i hi => (h_cap hi).trans (by unfold K₁; linarith [L_bounds.2]),?_⟩
  intro v hv
  by_cases hc : 3 ≤ v.items.card
  · linarith only [hLarge hc]
  have he := hAff inst (show v.items.card ≤ 2 by omega)
  have ht := v.value_le_size (by decide : 2 ≤ 2) hv.card
  norm_num at he ht
  linarith only [he,ht,L_bounds.2]

theorem linHalf (inst : Instance P I) (ht : 0 ≤ t) : Half inst (lin t inst) := by
  have hp : 0 < 2 + t := by linarith
  constructor
  · intro i
    exact div_nonneg (mul_nonneg (by norm_num) (inst.val_nonneg _)) hp.le
  intro i
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (inst.val_nonneg i))
    (by norm_num) (by linarith)

theorem mass_lin (t : ℝ) (inst : Instance P I) (S : Finset I) :
    mass (lin t inst) S = 13 * mass inst.val S / (2 + t) := by
  simp [mass,lin,linPrice,div_eq_mul_inv,mul_sum,sum_mul]

private theorem gPrivate (hi : i ∈ w.items) :
    mass (g inst) (w.items.erase i) ≤ s := by
  have ht := mul_le_mul_of_nonneg_left (w.drop hi).le (show 0 ≤ s by linarith [s_bounds.1])
  rw [mul_one] at ht
  exact (gSlope inst _).trans ht

private theorem hPrivate (hi : i ∈ w.items) :
    mass (h inst) (w.items.erase i) ≤ 71 / 10 := by
  linarith only [hScale inst (w.items.erase i),w.drop hi]

private theorem gAdd (e : A.Adj v w) :
    mass (g inst) (v.items ∪ w.items) ≤ mass (g inst) v.items + s := by
  obtain ⟨i,hi,hw⟩ := e.meet
  exact ((gNN inst).extra hi hw).trans (add_le_add le_rfl (gPrivate hw))

private theorem hAdd (e : A.Adj v w) :
    mass (h inst) (v.items ∪ w.items) ≤ mass (h inst) v.items + 71 / 10 := by
  obtain ⟨i,hi,hw⟩ := e.meet
  exact ((hNN inst).extra hi hw).trans (add_le_add le_rfl (hPrivate hw))

private theorem gPrivateHalf (hi : i ∈ w.items) (hx : 1 / 2 ≤ inst.val i) :
    mass (g inst) (w.items.erase i) ≤ 6 + 2 * δ := by
  by_cases hc : 3 ≤ (w.items.erase i).card
  · have ht := w.private_le_size hi (by decide : 2 ≤ 3) hc
    norm_num at ht
    linarith only [ht,hx,gScale inst (w.items.erase i),δ_bounds.1]
  have ha := gAff inst (show (w.items.erase i).card ≤ 2 by omega)
  norm_num at ha
  linarith only [ha,w.drop hi]

private theorem hPrivateHalf (hi : i ∈ w.items) (hx : 1 / 2 ≤ inst.val i) :
    mass (h inst) (w.items.erase i) ≤ 6 + 2 * L := by
  by_cases hc : 3 ≤ (w.items.erase i).card
  · have ht := w.private_le_size hi (by decide : 2 ≤ 3) hc
    norm_num at ht
    linarith only [ht,hx,hScale inst (w.items.erase i),L_bounds.1]
  have ha := hAff inst (show (w.items.erase i).card ≤ 2 by omega)
  norm_num at ha
  linarith only [ha,w.drop hi]

private theorem gPrivateBig (hi : i ∈ w.items) (hx : 2 / 3 ≤ inst.val i) :
    mass (g inst) (w.items.erase i) ≤ H := by
  by_cases hc : 2 ≤ (w.items.erase i).card
  · have ht := w.private_le_size hi (by decide : 2 ≤ 2) hc
    norm_num at ht
    linarith only [ht,hx,gScale inst (w.items.erase i),H_bounds.1]
  simpa using gCap inst (show (w.items.erase i).card ≤ 1 by omega)

private theorem hPrivateBig (hi : i ∈ w.items) (hx : 3 / 5 ≤ inst.val i)
    (hw : Thin inst w.items) : mass (h inst) (w.items.erase i) ≤ K₁ := by
  by_cases hc : 2 ≤ (w.items.erase i).card
  · have ht := w.private_le_size hi (by decide : 2 ≤ 2) hc
    norm_num at ht
    unfold K₁
    linarith only [ht,hx,hScale inst (w.items.erase i),L_bounds.1]
  have h' : ∀ j ∈ w.items.erase i, h inst j ≤ K₁ := fun _ hj => h_cap (hw _ (mem_erase.mp hj).2)
  simpa using cap_card (by unfold K₁; linarith [L_bounds.1])
    (show (w.items.erase i).card ≤ 1 by omega) h'

/-! Family budgets at the two elevated stops. -/

omit [Fintype I] in
private theorem mass_one_more {ψ : I → ℝ} {r : ℝ} (ht : T ⊆ K) (hc : K.card = T.card + 1)
    (h : ∀ i ∈ K, ψ i ≤ r) : mass ψ K ≤ mass ψ T + r := by
  obtain ⟨i,hi⟩ := card_eq_one.mp (show (K \ T).card = 1 by
    rw [card_sdiff_of_subset ht,hc,Nat.add_sub_cancel_left])
  have hi' : i ∈ K \ T := hi.symm ▸ mem_singleton_self _
  have he := mass_diff ψ ht
  rw [hi,mass_single] at he
  linarith only [he,h i (mem_sdiff.mp hi').1]

omit [Fintype I] in
private theorem three_sum {ψ : I → ℝ} {r s : ℝ} (hd : D.card = 3)
    (h : ∀ i ∈ D, ψ i ≤ s) (hi : i ∈ D) (hj : j ∈ D) (hn : j ≠ i)
    (h1 : ψ i ≤ r) (h2 : ψ j ≤ r) : mass ψ D ≤ 2 * r + s := by
  have he := mass_except (mem_erase.mpr ⟨hn,hj⟩)
    (show (D.erase i).card = 1 + 1 by rw [card_erase_of_mem hi,hd]) h2
    (fun _ hh _ => h _ (mem_erase.mp hh).2)
  norm_num at he
  linarith only [h1,he,mass_erase ψ hi]

theorem first_four {Z : StoppedState inst Q (g inst)} (_r : Residual Z q S)
    (t : Family Z.A q K) (_hs : K ⊆ S)
    (hk : K.card = 4) (ht : T ⊆ K) (hc : T.card = 3) : 13 / 6 < mass inst.val T := by
  obtain ⟨x,hx,hx'⟩ := t.least (card_pos.mp (by omega))
  obtain ⟨w,hw,hh,hv⟩ := family_cost (gRates inst) t hx (by omega)
  rw [hk] at hh hv
  norm_num at hh hv
  let D := K.erase x
  have hd : D.card = 3 := by unfold D; rw [card_erase_of_mem hx,hk]
  let F := fun i => mass (g inst) (w i)
  let E := fun i => mass (g inst) ((w i).erase i)
  have hf (i) (hi : i ∈ D) : F i ≤ 2 * H := by
    obtain ⟨v,_,he,_⟩ := hw _ hi
    unfold F
    rw [he]
    exact gBound v
  have he (i) (hi : i ∈ D) : E i ≤ (6 + 2 * δ) := by
    obtain ⟨v,_,he,hi'⟩ := hw _ hi
    unfold E
    rw [he]
    exact gPrivateHalf hi' (hx' _ hi)
  have heavy (i) (hi : i ∈ D) (h : H < E i) : F i ≤ 49 / 5 := by
    obtain ⟨v,_,he,hi'⟩ := hw _ hi
    unfold E at h
    unfold F
    rw [he] at h ⊢
    apply gLarge
    by_contra! hn
    have hc' : (v.items.erase i).card ≤ 1 := by rw [card_erase_of_mem hi']; omega
    have hcap := gCap inst hc'
    norm_num at hcap
    exact h.not_ge hcap
  have bound : mass E D ≤ (6 + 2 * δ) + 2 * H := by
    by_cases h : ∃ i ∈ D, H < E i
    · obtain ⟨i,hi,hi'⟩ := h
      have h' : ∀ j ∈ D, j ≠ i → E j ≤ H := by
        intro j hj hn
        by_contra! hj'
        have hm := three_sum hd hf hi hj hn (heavy i hi hi') (heavy j hj hj')
        change 39 < g inst x + mass F D at hh
        have hcap : g inst x ≤ H := g_H inst _
        linarith only [hm,hh,hcap,H_bounds.2]
      have h'' := mass_except hi (show D.card = 2 + 1 from hd) (he i hi) h'
      norm_num at h''
      exact h''
    push Not at h
    have hm := mass_const h
    rw [hd] at hm
    norm_num at hm
    linarith only [hm,H_bounds.2,δ_bounds.1]
  have ht' := mass_one_more (ψ := g inst) ht (by omega) (fun _ _ => g_H inst _)
  have hg := gAffine inst T
  rw [hc] at hg
  norm_num at hg
  change 39 < mass (g inst) K + mass E D at hv
  linarith only [hv,ht',bound,hg,H_bounds.2,δ_bounds.2]

private theorem triangle_budget {Z : StoppedState inst Q φ} {r : ℝ}
    (hr : Rates inst φ) (t : Family Z.A q K) (hk : K.card = 3)
    (hx : x ∈ K) (hp : ∀ i ∈ K.erase x, ∀ w ∈ Z.A.V, i ∈ w.items →
      mass φ (w.items.erase i) ≤ r) : 26 < mass φ K + 2 * r := by
  obtain ⟨w,hw,_,hh⟩ := family_cost hr t hx (by omega)
  have he (i) (hi : i ∈ K.erase x) : mass φ ((w i).erase i) ≤ r := by
    obtain ⟨v,hv,he,hi'⟩ := hw i hi
    rw [he]
    exact hp i hi v hv hi'
  have hm := mass_const he
  rw [card_erase_of_mem hx,hk] at hm
  rw [hk] at hh
  norm_num at hm hh
  linarith only [hm,hh]

theorem first_triangle_item {Z : StoppedState inst Q (g inst)}
    (t : Family Z.A q K) (hk : K.card = 3) (hx : x ∈ K) : 1 / 5 < inst.val x := by
  by_contra! h
  have ht := triangle_budget (r := H) (gRates inst) t hk hx (by
    intro i hi w _ hi'
    obtain ⟨hn,hi⟩ := mem_erase.mp hi
    exact gPrivateBig hi' (by linarith only [h,t.ge hi hx hn]))
  have he := gCap inst (show (K.erase x).card ≤ 2 by rw [card_erase_of_mem hx,hk])
  norm_num at he
  linarith only [ht,he,h,mass_erase (g inst) hx,g_δ inst x,δ_bounds.2,H_bounds.2]

private theorem first_max {Z : StoppedState inst Q (g inst)}
    (ha : Largest inst S a) (t : Family Z.A q K) (hs : K ⊆ S) (hk : K.card = 3) :
    2 / 3 < inst.val a := by
  obtain ⟨x,hx,hl⟩ := t.least (card_pos.mp (by omega))
  have ht := triangle_budget (gRates inst) t hk hx
    (fun _ hi _ _ hw => gPrivateHalf hw (hl _ hi))
  have he := mass_const (A := K) (f := g inst) (r := 6 * inst.val a + δ)
    (fun i hi => by linarith only [g_δ inst i,ha.le _ (hs hi)])
  rw [hk] at he
  norm_num at he
  linarith only [ht,he,δ_bounds.2]

theorem second_triangle {Z : StoppedState inst Q (h inst)} (t : Family Z.A q K)
    (hk : K.card = 3) (hx : x ∈ K) (hy : y ∈ K) (hn : x ≠ y) :
    13 < H + 6 * (inst.val x + inst.val y) := by
  obtain ⟨i,hi,hl⟩ := t.least (card_pos.mp (by omega))
  have ht := triangle_budget (hRates inst) t hk hi
    (fun _ hj _ _ hw => hPrivateHalf hw (hl _ hj))
  have he := mass_one_more (ψ := h inst) (insert_subset hx (singleton_subset_iff.mpr hy))
    (by rw [card_pair hn,hk]) (fun j hj => h_cap (t.thin (by omega) j hj))
  rw [mass_pair _ hn,K₁] at he
  linarith only [ht,he,h_L inst x,h_L inst y,L_bounds.2,H_bounds.1]

section Linear
variable {Z : StoppedState inst Q (lin t inst)}

theorem lin_bundle_gt (ht0 : 0 ≤ t) (_ht1 : t ≤ 1 / 6) (hv : v ∈ Z.A.V) :
    1 + t < mass inst.val v.items := by
  obtain ⟨w,e⟩ := incident hv
  obtain ⟨B,b⟩ := Z.blast e
  obtain ⟨i,hi,hw⟩ := e.meet
  have h := Z.one (linHalf inst ht0).nn b.batch
  rw [mass_lin,lt_div_iff₀ (by linarith : 0 < 2 + t)] at h
  linarith only [h,union_add hi hw]

theorem lin_residual_dichotomy (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 6) (r : Residual Z q S) :
    mass inst.val S < 1 ∨ 1 + t < mass inst.val S := by
  rcases lt_or_ge (mass inst.val S) 1 with h|h
  · exact .inl h
  have hn : S.Nonempty := by
    by_contra! he
    rw [he,mass_empty] at h
    norm_num at h
  obtain ⟨a,ha⟩ := largest inst hn
  obtain ⟨v,hv,_,_,_,_,hp⟩ := r.prefix h ha
  exact .inr ((lin_bundle_gt ht0 ht1 hv).trans_le ((valNN inst).mono hp.sub))

theorem lin_triangle_pair_gt (ht0 : 0 ≤ t) (_ht1 : t ≤ 1 / 6)
    (f : Family Z.A q K) (hk : K.card = 3) (hx : x ∈ K) (hy : y ∈ K) (hn : x ≠ y) :
    1 + 2 * t < inst.val x + inst.val y := by
  have hp : 0 < 2 + t := by linarith
  have ht := triangle_budget (r := 13 / (2 + t)) (linHalf inst ht0).rates f hk hx (by
    intro i _ w _ hi
    rw [mass_lin]
    exact div_le_div_of_nonneg_right (by linarith only [w.drop hi]) hp.le)
  rw [mass_lin,← mul_div_assoc,← add_div,lt_div_iff₀ hp] at ht
  have he := mass_one_more (insert_subset hx (singleton_subset_iff.mpr hy))
    (by rw [card_pair hn,hk]) (fun j hj => (f.thin (by omega) j hj).le)
  rw [mass_pair _ hn] at he
  linarith only [he,ht]
end Linear

/-! If a paid neighbor has a copy of the initial label, that copy survives.
The same argument applies to a second shot in a descendant. -/
section Copies
variable {Z : StoppedState inst Q φ}

private theorem copy_keep (r : Rates inst φ) (hs : State.Sub Z.A A) (e : Shot A B v w)
    (hu : u ∈ A.V) (hp : u.player = v.player) (he : u.items = w.items) : u ∈ B.V :=
  e.same hu (fun h => Z.unequal r (hs.adj e.adj) (by rw [← h,he])) hp
    (fun h => Z.unequal r (hs.adj h) he.symm)

private theorem copy_cost {b : ℝ} (r : Rates inst φ) (e : Shot Z.A A v w)
    (hu : u ∈ Z.A.V) (hp : u.player = v.player) (he : u.items = w.items)
    (h : ∀ (z : Bundle inst 1) (i : I), i ∈ z.items → mass φ (z.items.erase i) ≤ b) :
    26 < mass φ (v.items ∪ w.items) + b := by
  obtain ⟨B,z,f⟩ := force (copy_keep r (.refl _) e hu hp he)
  obtain ⟨i,hi,hz⟩ := f.adj.meet
  have hm := Z.two r.nn (e.batch.trans f.batch)
  rw [he,← union_assoc,union_assoc v.items w.items w.items,union_idempotent] at hm
  have hi' : i ∈ w.items := he ▸ hi
  linarith only [hm,r.nn.extra (mem_union_right v.items hi') hz,h z i hz]

private theorem inter_bound {b : ℝ} (hr : Rates inst φ) (r : Residual Z q S)
    (e : Shot Z.A A v w) (hp : v.player = q)
    (h : ∀ (z : Bundle inst 1) (i : I), i ∈ z.items → mass φ (z.items.erase i) ≤ b)
    (hb : mass φ (v.items ∪ w.items) + b ≤ 26) : mass inst.val (S ∩ w.items) < 1 := by
  by_contra! hn
  have he := w.eq_of_ge inter_subset_right hn
  obtain ⟨u,hu,hq,hu'⟩ := r.copy (w := w) (he.le.trans inter_subset_left)
  exact hb.not_gt (copy_cost hr e hu (hq.trans hp.symm) hu' h)

private theorem spokes_cost (hr : Rates inst φ) (e : Shot Z.A A v w)
    (tv : Pair v a c) (hw : c ∈ w.items)
    (f : Shot A B u z) (tu : Pair u a j) (hz : j ∈ z.items) :
    26 < φ a + mass φ w.items + mass φ z.items := by
  have h := Z.two hr.nn (e.batch.trans f.batch)
  rw [tv.union hw,tu.union hz,insert_union,union_insert,insert_idem] at h
  linarith only [h,hr.nn.insert a (w.items ∪ z.items),hr.nn.union w.items z.items]

private theorem partner_small (r : Residual Z q S) (ht : ¬HasFamily Z.A q S 3)
    (ha : a ∈ S) (hb : b ∈ partners inst S a) (hc : c ∈ partners inst S a) (hn : b ≠ c) :
    inst.val b + inst.val c < 1 :=
  lt_of_not_ge fun he => ht ⟨_,triangle r ha hb hc hn he⟩

private theorem next_spoke (hr : Rates inst φ) (r : Residual Z q S) (e : Shot Z.A A v w)
    (hp : v.player = q) (tv : Pair v a b) (hw : b ∈ w.items) (ha : a ∉ w.items)
    (ha' : a ∈ S) (hc : c ∈ partners inst S a) (hn : c ∉ w.items) :
    ∃ B u z, Shot A B u z ∧ u.player = q ∧ Pair u a c ∧ c ∈ z.items ∧ a ∉ z.items := by
  obtain ⟨hn',hc,hac⟩ := partner.mp hc
  obtain ⟨u,hu,hq,tu⟩ := r.pair ha' hc hn'.symm hac
  have hu' := e.keep hu (hq.trans hp.symm) (by
    intro i hi
    rcases tu.mem.mp hi with rfl|rfl
    · exact ha
    · exact hn)
  have h0 := e.batch
  rw [tv.union hw] at h0
  have hb : mass φ w.items ≤ 13 * (1 : ℕ) := by
    norm_num
    exact hr.bundle _ (Z.ready.thin _ e.adj.right)
  obtain ⟨B,z,f,hz,hna⟩ := Z.prescribe hr h0 hb hu' tu
  exact ⟨B,u,z,f,hq,tu,hz,hna⟩
end Copies

namespace First
variable {Z : StoppedState inst Q (g inst)}

private theorem mono (h : inst.val x ≤ inst.val y) : g inst x ≤ g inst y :=
  gPrice_mono h

private theorem pair_cost (hi : i ∈ w.items) (hc : w.items.card = 2) :
    mass (g inst) w.items ≤ g inst i + H := by
  obtain ⟨j,t⟩ := pair_of_two hc hi
  rw [t.sum]
  exact add_le_add le_rfl (g_H _ _)

private theorem small_cost (hi : i ∈ w.items) (hx : inst.val i ≤ 1 / 2) :
    mass (g inst) w.items ≤ 49 / 5 := by
  by_cases hc : 3 ≤ w.items.card
  · exact gLarge hc
  have ht := gCap inst (show (w.items.erase i).card ≤ 1 by rw [card_erase_of_mem hi]; omega)
  norm_num at ht
  linarith only [ht,mass_erase (g inst) hi,g_δ inst i,hx,δ_bounds.2,H_bounds.2]

private theorem private_large (hi : i ∈ w.items) (hc : 3 ≤ w.items.card) :
    mass (g inst) (w.items.erase i) ≤ 12 * (1 - inst.val i) + 2 * δ := by
  by_cases h : 3 ≤ (w.items.erase i).card
  · have ht := w.private_le_size hi (by decide : 2 ≤ 3) h
    norm_num at ht
    linarith only [ht,δ_bounds.1,gScale inst (w.items.erase i),inst.val_nonneg i]
  have he : (w.items.erase i).card = 2 := by rw [card_erase_of_mem hi] at *; omega
  have ht := w.private_le_size hi (by decide : 2 ≤ 2) he.ge
  have hg := gAff inst he.le
  norm_num at ht hg
  linarith only [ht,hg]

private theorem triple_cost (hc : v.items.card = 3) (ha : a ∈ v.items)
    (hx : 2 / 3 ≤ inst.val a) (hi : i ∈ v.items) (hw : i ∈ w.items) :
    mass (g inst) v.items + mass (g inst) (w.items.erase i) ≤ 81 / 5 := by
  have hv := gAff inst hc.le
  norm_num at hv
  by_cases hn : 6 ≤ (w.items.erase i).card
  · have ht := w.private_le_size hw (by decide : 2 ≤ 6) hn
    norm_num at ht
    have hh := gScale inst (w.items.erase i)
    linarith only [hv,ht,hh,v.lt_add hi,w.drop hw,δ_bounds.2]
  have ht := v.private_le_size ha (by decide : 2 ≤ 2) (by rw [card_erase_of_mem ha,hc])
  have hg := gAff inst (show (w.items.erase i).card ≤ 5 by omega)
  norm_num at ht hg
  linarith only [hv,ht,hg,hx,mass_erase inst.val ha,w.drop hw,δ_bounds.2]

/-- A rational upper bound for each of the single explosions in Case I. -/
private theorem single_cost (hc : 3 ≤ v.items.card) (ha : a ∈ v.items)
    (hx : 2 / 3 ≤ inst.val a) (hi : i ∈ v.items) (hw : i ∈ w.items) :
    mass (g inst) (v.items ∪ w.items) ≤ 81 / 5 := by
  apply ((gNN inst).extra hi hw).trans
  by_cases h3 : v.items.card = 3
  · exact triple_cost h3 ha hx hi hw
  by_cases h4 : v.items.card = 4
  · have ht := v.private_le_size ha (by decide : 2 ≤ 3) (by rw [card_erase_of_mem ha,h4])
    have hv := gAff inst h4.le
    norm_num at ht hv
    linarith only [hv,ht,hx,mass_erase inst.val ha,gPrivate hw,s_bounds.2,δ_bounds.2]
  have ht := v.private_le_size ha (by decide : 2 ≤ 4) (by rw [card_erase_of_mem ha]; omega)
  norm_num at ht
  linarith only [ht,hx,gScale inst (v.items.erase a),mass_erase (g inst) ha,g_δ inst a,
    gPrivate hw,s_bounds.2,δ_bounds.2]

private theorem small_pair (t : Pair u a j)
    (ha : 2 / 3 ≤ inst.val a) (hj : inst.val j ≤ 1 / 2) (e : B.Adj u z) :
    mass (g inst) (u.items ∪ z.items) ≤ 81 / 5 := by
  rcases t.side e with h|h
  · have hh := (gNN inst).extra t.left h
    rw [t.sum] at hh
    linarith only [hh,g_H inst a,g_δ inst j,hj,δ_bounds.2,H_bounds.2,gPrivateBig h ha]
  rw [t.union h]
  linarith only [small_cost h hj,(gNN inst).insert a z.items,g_H inst a,H_bounds.2]

/-- In the uncapped part the slope is 18 - 2s. Above the cap it is -2s. -/
private theorem peak (ha : a ∈ v.items) (hc : 3 ≤ v.items.card) :
    mass (g inst) v.items + s + 2 * max (49 / 5) (g inst a + H) ≤ 39 := by
  rcases le_total (g inst a + H) (49 / 5) with h|h
  · rw [max_eq_left h]
    linarith only [gLarge hc,s_bounds.2]
  rw [max_eq_right h]
  have hp := v.private_le_size ha (by decide : 2 ≤ 2) (by rw [card_erase_of_mem ha]; omega)
  norm_num at hp
  have hs : 0 ≤ s := by linarith [s_bounds.1]
  have hm : 3 * g inst a + 2 * s * (1 - inst.val a) + 2 * H + s ≤ 39 := by
    rcases le_total (inst.val a) (1 - L / 6) with h|h
    · have ht := mul_le_mul_of_nonneg_left h (show 0 ≤ 18 - 2 * s by linarith [s_bounds.2])
      linarith only [ht,g_δ inst a,coupled.2.1,peak_eq]
    linarith only [mul_le_mul_of_nonneg_left h hs,g_H inst a,peak_eq]
  linarith only [hm,mul_le_mul_of_nonneg_left hp.le hs,mass_erase (g inst) ha,
    gSlope inst (v.items.erase a)]

private theorem keep (e : Shot A B v w) (hv : v.player = q) (h : Family A q K)
    (hk : K ⊆ S \ w.items) : Family B q K :=
  h.keep e hv Subset.rfl (fun _ hi => (mem_sdiff.mp (hk hi)).2)

private theorem no_triangle (r : Residual Z q S) (e : Shot Z.A A v w) (hp : v.player = q)
    (ha : Largest inst (S \ w.items) a) (hv : a ∈ v.items) (hc : 3 ≤ v.items.card) :
    ¬HasFamily Z.A q (S \ w.items) 3 := by
  intro t
  obtain ⟨b,c,ht⟩ := top_three ha t
  obtain ⟨hs,hk,tk⟩ := triangle (r.sub sdiff_subset) ha.mem ht.hb ht.hc ht.cb.symm ht.pair
  let K : Finset I := {a,b,c}
  have hka : a ∈ K := mem_insert_self _ _
  obtain ⟨B,x,z,hx,hz,k⟩ := Z.family_any (gRates inst) e.batch.run.sub
    (keep e hp tk hs) ⟨a,hka⟩
  rw [hk] at k
  have hm := Z.three (gNN inst) (e.batch.trans k)
  have hax : g inst x ≤ g inst a := mono (ha.le _ (hs hx))
  let D := K.erase x
  have he (i) (hi : i ∈ D) :
      mass (g inst) (z i) ≤ max (49 / 5) (g inst a + H) := by
    obtain ⟨u,hu,hu',hi'⟩ := hz _ hi
    rw [hu']
    by_cases h : 3 ≤ u.items.card
    · exact (gLarge h).trans (le_max_left _ _)
    have h2 := (Z.ready.thin u hu).card
    exact ((pair_cost hi' (by omega)).trans (add_le_add
      (mono (ha.le i (hs (mem_erase.mp hi).2))) le_rfl)).trans (le_max_right _ _)
  have hd : D.card = 2 := by unfold D K; rw [card_erase_of_mem hx,hk]
  have hsum := ((gNN inst).bi D z).trans (mass_const he)
  rw [hd,Nat.cast_ofNat] at hsum
  have hmem : a ∈ insert x (D.biUnion z) := by
    by_cases h : a = x
    · exact mem_insert.mpr (.inl h)
    have hi := mem_erase.mpr ⟨h,hka⟩
    obtain ⟨u,_,hu,ha'⟩ := hz _ hi
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨a,hi,hu.symm ▸ ha'⟩)
  have hh := (gNN inst).shared (mem_union_left w.items hv) hmem
  change 39 < mass (g inst) ((v.items ∪ w.items) ∪ insert x (D.biUnion z)) at hm
  linarith only [hm,hh,(gNN inst).insert x (D.biUnion z),hsum,hax,
    gAdd e.adj,peak hv hc]

private theorem second_small (r : Residual Z q D) (ha : Largest inst D a)
    (hx : Largest inst (partners inst D a) x) (ht : ¬HasFamily Z.A q D 3)
    (hy : y ∈ D) (hya : y ≠ a) (hyx : y ≠ x) : inst.val y ≤ 1 / 2 := by
  by_contra! h
  have hp : y ∈ partners inst D a := partner.mpr ⟨hya,hy,by linarith only [h,ha.le _ hy]⟩
  exact ht ⟨_,triangle r ha.mem hx.mem hp hyx.symm (by linarith only [h,hx.le _ hp])⟩

/-- In Case 1b the second explosion must take an outside pair. -/
private theorem escape (r : Residual Z q D) (ha : Largest inst D a)
    (hx : Largest inst (partners inst D a) x) (ht : ¬HasFamily Z.A q D 3)
    (h : 2 / 3 ≤ inst.val a) (k : Batch Z.A A 1 S) (hs : a ∈ S)
    (hg : mass (g inst) S ≤ 81 / 5) (hu : u ∈ A.V) (tu : Pair u a x) :
    ∃ B z y, Shot A B u z ∧ Pair z x y ∧ y ∉ D := by
  obtain ⟨B,z,e,hz⟩ := Z.direction (gRates inst) k.run.sub hu tu
  rcases hz with ⟨hz,hn⟩ | ⟨hz,_,om⟩
  · have hm := Z.two (gNN inst) (k.trans e.batch)
    have hcost : 49 / 5 < mass (g inst) z.items := by
      have hh := (gNN inst).shared hs (mem_union_left z.items tu.left)
      rw [tu.union hz] at hm hh
      linarith only [hg,hm,hh,(gNN inst).insert a z.items]
    have hc := (Z.ready.thin z (k.run.sub.verts e.adj.right)).card
    have h3 : ¬3 ≤ z.items.card := fun hc => hcost.not_ge (gLarge hc)
    obtain ⟨y,ty⟩ := pair_of_two (by omega) hz
    refine ⟨B,z,y,e,ty,fun hy => ?_⟩
    have hya : y ≠ a := fun he => hn (he ▸ ty.right)
    exact hcost.not_ge (small_cost ty.right (second_small r ha hx ht hy hya ty.ne.symm))
  linarith only [Z.two (gNN inst) (k.trans om),hg,(gNN inst).extra hs hz,
    gPrivateBig hz h,H_bounds.2]

private theorem no_outside (r : Residual Z q S) (e : Shot Z.A A v w) (hp : v.player = q)
    (ha : Largest inst (S \ w.items) a) (hx : Largest inst (partners inst (S \ w.items) a) x)
    (ht : ¬HasFamily Z.A q (S \ w.items) 3) (h : 2 / 3 ≤ inst.val a) (hv : a ∈ v.items)
    (hg : mass (g inst) (v.items ∪ w.items) ≤ 81 / 5) (hd : 2 < mass inst.val (S \ w.items)) :
    False := by
  let D := S \ w.items
  have rd : Residual Z q D := r.sub sdiff_subset
  obtain ⟨hxa,hx',hx''⟩ := partner.mp hx.mem
  obtain ⟨u,hu,hq,tu⟩ := rd.pair ha.mem hx' hxa.symm hx''
  have hsub : u.items ⊆ D := by rw [tu.eq]; exact insert_subset ha.mem (singleton_subset_iff.mpr hx')
  have hu' := e.keep hu (hq.trans hp.symm) (fun _ hi => (mem_sdiff.mp (hsub hi)).2)
  obtain ⟨B,z,y,k,tz,hy⟩ := escape rd ha hx ht h e.batch (mem_union_left _ hv) hg hu' tu
  have ha' := ha.sub (erase_subset x _) (mem_erase.mpr ⟨hxa.symm,ha.mem⟩)
  have h1 : 1 ≤ mass inst.val (D.erase x) := by
    linarith only [hd,mass_erase inst.val hx',rd.thin x hx']
  obtain ⟨v',hv',hp',ha'',_,_,pr⟩ := (rd.sub (erase_subset x _)).prefix h1 ha'
  have hvA := e.keep hv' (hp'.trans hp.symm) (fun _ hi =>
    (mem_sdiff.mp (mem_erase.mp (pr.sub hi)).2).2)
  have hvB := k.keep hvA (hp'.trans hq.symm) (by
    intro i hi hi'
    obtain ⟨hn,hi⟩ := mem_erase.mp (pr.sub hi)
    exact hy (((tz.mem.mp hi').resolve_left hn) ▸ hi))
  obtain ⟨C,w',k'⟩ := force hvB
  have hc := (Z.ready.thin v' hv').card
  have h3 : mass (g inst) (v'.items ∪ w'.items) ≤ 81 / 5 := by
    by_cases h3 : 3 ≤ v'.items.card
    · obtain ⟨j,hj,hw'⟩ := k'.adj.meet
      exact single_cost h3 ha'' h hj hw'
    obtain ⟨j,tj⟩ := pair_of_two (by omega) ha''
    obtain ⟨hn,hj⟩ := mem_erase.mp (pr.sub tj.right)
    exact small_pair tj h (second_small rd ha hx ht hj tj.ne.symm hn) k'.adj
  have hm := Z.three (gNN inst) ((e.batch.trans k.batch).trans k'.batch)
  have hs := mem_union_left w.items hv
  have hh := (gNN inst).shared hs (mem_union_left z.items tu.left)
  have hh' := (gNN inst).shared (mem_union_left (u.items ∪ z.items) hs)
    (mem_union_left w'.items ha'')
  rw [tu.union tz.left] at hm hh hh'
  linarith only [hm,hg,h3,hh,hh',(gNN inst).insert a z.items,pair_cost tz.left tz.card,
    mono (ha.le x hx'),H_bounds.2]

private theorem large_base (r : Residual Z q S) (t : TopThree inst S a b c)
    (hs : 3 ≤ mass inst.val S) (h : 1 ≤ mass inst.val (S \ partners inst S a)) : False := by
  obtain ⟨v,hv,hp,hva,hc,_⟩ := r.base t.first h
  obtain ⟨w,ev,ha⟩ := Z.miss (gRates inst) hv a
  obtain ⟨A,k⟩ := Z.blast ev
  obtain ⟨i,hi,hw⟩ := ev.meet
  obtain ⟨ts,tc,tf⟩ := triangle r t.first.mem t.hb t.hc t.cb.symm t.pair
  have hmax := (first_max t.first tf ts tc).le
  have hg := single_cost hc hva hmax hi hw
  have hm := inter_bound (gRates inst) r k.shot hp (fun _ _ hh => gPrivate hh)
    (by linarith only [hg,s_bounds.2])
  have hd : 2 < mass inst.val (S \ w.items) := by
    linarith only [hs,hm,mass_split inst.val S w.items]
  have ha' := t.first.sub sdiff_subset (mem_sdiff.mpr ⟨t.first.mem,ha⟩)
  have hn : (partners inst (S \ w.items) a).Nonempty := by
    have aux (j) (hj : j ∈ partners inst S a) (h : j ∉ w.items) :
        (partners inst (S \ w.items) a).Nonempty := by
      obtain ⟨hn,hj,h⟩ := partner.mp hj
      exact ⟨j,partner.mpr ⟨hn,mem_sdiff.mpr ⟨hj,by assumption⟩,h⟩⟩
    by_cases hb : b ∈ w.items
    · apply aux c t.hc
      intro hc
      have hsub : ({b,c} : Finset I) ⊆ S ∩ w.items := insert_subset
        (mem_inter.mpr ⟨(partner.mp t.hb).2.1,hb⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(partner.mp t.hc).2.1,hc⟩))
      have hh := (valNN inst).mono hsub
      rw [mass_pair _ t.cb.symm] at hh
      exact hm.not_ge (t.pair.trans hh)
    exact aux b t.hb hb
  obtain ⟨x,hx⟩ := largest inst hn
  exact no_outside r k.shot hp ha' hx (no_triangle r k.shot hp ha' hva hc) hmax hva hg hd

/-! Case II. The eight-private estimate needs both the full discount and
the sharp rational bounds on the cap and intercept. -/

private theorem eight_cost (hj : j ∈ w.items) (hc : inst.val c + inst.val j < 1)
    (hn : (w.items.erase j).card = 8) :
    4 * H + g inst c + mass (g inst) w.items ≤ 39 := by
  have he := mass_erase (g inst) hj
  have ha := gAff inst hn.le
  have hp := w.private_le_size hj (by decide : 2 ≤ 8) hn.ge
  norm_num at ha hp
  rcases lt_or_ge (inst.val c) u₁ with hl|hl
  · unfold u₁ at hl
    linarith only [he,ha,hp,w.drop hj,g_δ inst c,g_δ inst j,hl,δ_bounds.2,H_bounds.2]
  rcases le_or_gt (inst.val c) u₂ with hr|hr
  · have hd : g inst c = 6 * inst.val c + δ - γ := gPrice_discount ⟨hl,hr⟩
    unfold γ at hd
    linarith only [he,ha,w.drop hj,hd,g_δ inst j,hc,δ_bounds.2,H_bounds.2]
  unfold u₂ at hr
  have hsj := mul_le_mul_of_nonneg_right s_bounds.2.le (inst.val_nonneg j)
  linarith only [he,ha,w.drop hj,g_δ inst c,g_s inst j,hsj,hc,hr,δ_bounds.2,H_bounds.2]

private theorem nine_cost (hj : j ∈ w.items) (hc : inst.val c + inst.val j < 1)
    (hn : 9 ≤ (w.items.erase j).card) :
    4 * H + g inst c + mass (g inst) w.items ≤ 39 := by
  have he := mass_erase (g inst) hj
  have ha := gScale inst (w.items.erase j)
  have hp := w.private_le_size hj (by decide : 2 ≤ 9) hn
  norm_num at hp
  have hsj := mul_le_mul_of_nonneg_right s_bounds.2.le (inst.val_nonneg j)
  rcases lt_or_ge (inst.val c) u₁ with hl|hl
  · unfold u₁ at hl
    linarith only [he,ha,hp,w.drop hj,g_δ inst c,g_s inst j,hsj,hl,δ_bounds.2,H_bounds.2]
  rcases le_or_gt (inst.val c) u₂ with hr|hr
  · have hd : g inst c = 6 * inst.val c + δ - γ := gPrice_discount ⟨hl,hr⟩
    unfold γ at hd
    linarith only [he,ha,hp,w.drop hj,hd,g_s inst j,hsj,hc,δ_bounds.2,H_bounds.2]
  unfold u₂ at hr
  linarith only [he,ha,w.drop hj,g_δ inst c,g_s inst j,hsj,hc,hr,δ_bounds.2,H_bounds.2]

theorem sharp_three (hj : j ∈ w.items) (hc : inst.val c + inst.val j < 1) :
    4 * H + g inst c + mass (g inst) w.items ≤ 39 := by
  rcases lt_trichotomy (w.items.erase j).card 8 with hn|hn|hn
  · have ha := gAff inst (show (w.items.erase j).card ≤ 7 by omega)
    norm_num at ha
    linarith only [mass_erase (g inst) hj,ha,w.drop hj,g_δ inst c,g_δ inst j,
      hc,δ_bounds.2,H_bounds.2]
  · exact eight_cost hj hc hn
  exact nine_cost hj hc hn

private theorem missed (r : Residual Z q S) (t : TopThree inst S a b c)
    (h4 : ¬HasFamily Z.A q S 4) (e : Shot Z.A A v w) (hp : v.player = q)
    (tv : Pair v a c) (hw : c ∈ w.items) (hE : 1 ≤ mass inst.val ((partners inst S a).erase b)) :
    ∃ j ∈ (partners inst S a).erase b, j ∉ w.items := by
  by_contra! hn
  have he : w.items = (partners inst S a).erase b := w.eq_of_ge (fun _ hi => hn _ hi) hE
  have hsub : w.items ⊆ S := by
    rw [he]
    exact fun _ hi => (partner.mp (mem_erase.mp hi).2).2.1
  have hc := (Z.ready.thin w e.adj.right).card
  have h3 : 3 ≤ w.items.card := by
    by_contra! h
    obtain ⟨j,tj⟩ := pair_of_two (by omega) hw
    exact (t.small r h4 (he ▸ tj.right) tj.ne.symm).not_ge tj.ge
  have hh := inter_bound (gRates inst) r e hp (fun _ _ hi => gPrivate hi) (by
    rw [tv.union hw]
    linarith only [(gNN inst).insert a w.items,g_H inst a,gLarge h3,H_bounds.2,s_bounds.2])
  rw [inter_eq_right.mpr hsub] at hh
  exact hh.not_ge w.one

private theorem misses_b (r : Residual Z q S) (t : TopThree inst S a b c)
    (e : Shot Z.A A v w) (tv : Pair v a c) (hw : c ∈ w.items)
    (k : Shot A B u z) (tu : Pair u a j) (hp : u.player = q)
    (hj : j ∈ (partners inst S a).erase b) (hz : j ∈ z.items) : b ∉ z.items := by
  intro hb
  have h2 := (Z.ready.thin _ (e.batch.run.sub.verts k.adj.right)).card
  have h3 : 3 ≤ z.items.card := by
    by_contra! h
    obtain ⟨hn,hj⟩ := mem_erase.mp hj
    have hbj : 1 ≤ inst.val b + inst.val j := by
      have he := eq_of_subset_of_card_le (insert_subset hb (singleton_subset_iff.mpr hz))
        (by rw [card_pair hn.symm]; omega)
      exact (show Pair z b j from ⟨hn.symm,he.symm⟩).ge
    have tri := (triangle r t.first.mem t.hb hj hn.symm hbj).2.2
    have hsub : u.items ⊆ ({a,b,j} : Finset I) := by
      rw [tu.eq]
      exact insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (by simp))
    exact Z.restriction (gRates inst) (.refl _) tri hp hsub
      (e.batch.run.sub.adj k.adj) tu.right hz tu.card b (by simp) hn.symm hb
  have hm := spokes_cost (gRates inst) e tv hw k tu hz
  by_cases h : 3 ≤ w.items.card
  · linarith only [hm,gLarge h,gLarge h3,g_H inst a,H_bounds.2]
  have hc := (Z.ready.thin _ e.adj.right).card
  have hu := pair_cost hw (by omega)
  linarith only [hm,hu,g_H inst a,g_δ inst c,g_δ inst b,
    private_large hb h3,mass_erase (g inst) hb,t.second.le _ t.hc,H_bounds.2,δ_bounds.2]

private theorem third_cost (t : Pair u a b) (hab : inst.val b ≤ inst.val a)
    (e : B.Adj u z) :
    mass (g inst) (u.items ∪ z.items) ≤ g inst a + 2 * H := by
  rcases t.side e with h|h
  · rw [t.symm.union h]
    exact ((gNN inst).insert _ _).trans (add_le_add (mono hab) (gBound z))
  rw [t.union h]
  exact ((gNN inst).insert _ _).trans (add_le_add le_rfl (gBound z))

private theorem finish_three (r : Residual Z q S) (t : TopThree inst S a b c)
    (e : Shot Z.A A v w) (hp : v.player = q) (tv : Pair v a c)
    (hw : c ∈ w.items) (ha : a ∉ w.items) (hb : b ∉ w.items)
    (k : Shot A B u z) (hq : u.player = q) (tu : Pair u a j)
    (hz : j ∈ z.items) (hna : a ∉ z.items) (hnb : b ∉ z.items)
    (hc : inst.val c + inst.val j < 1) (hj : inst.val j ≤ inst.val c) : False := by
  obtain ⟨_,hb',h1⟩ := partner.mp t.hb
  obtain ⟨u',hu',hp',tu'⟩ := r.pair t.first.mem hb' t.ba.symm h1
  have huA := e.keep hu' (hp'.trans hp.symm) (by
    intro i hi
    rcases tu'.mem.mp hi with rfl|rfl
    · exact ha
    · exact hb)
  have huB := k.keep huA (hp'.trans hq.symm) (by
    intro i hi
    rcases tu'.mem.mp hi with rfl|rfl
    · exact hna
    · exact hnb)
  obtain ⟨C,z',k'⟩ := force huB
  have hm := Z.three (gNN inst) ((e.batch.trans k.batch).trans k'.batch)
  have hs := (gNN inst).shared (mem_union_left (u.items ∪ z.items)
    (mem_union_left w.items tv.left)) (mem_union_left z'.items tu'.left)
  rw [tv.union hw,tu.union hz,insert_union,union_insert,insert_idem] at hm hs
  have hg : 39 < 3 * H + mass (g inst) w.items + mass (g inst) z.items := by
    linarith only [hm,hs,third_cost tu' (t.first.le _ hb') k'.adj,
      (gNN inst).insert a (w.items ∪ z.items),(gNN inst).union w.items z.items,g_H inst a]
  by_cases h : 3 ≤ w.items.card
  · have h' : inst.val j ≤ 1 / 2 := by linarith only [hj,hc]
    linarith only [hg,gLarge h,small_cost hz h',H_bounds.2]
  have h2 := (Z.ready.thin _ e.adj.right).card
  linarith only [hg,pair_cost hw (by omega),sharp_three hz hc]

private theorem small_base (r : Residual Z q S) (t : TopThree inst S a b c)
    (h4 : ¬HasFamily Z.A q S 4) (hs : 3 ≤ mass inst.val S)
    (h : mass inst.val (S \ partners inst S a) < 1) : False := by
  have hE : 1 ≤ mass inst.val ((partners inst S a).erase b) := by
    have hsub : partners inst S a ⊆ S := fun _ hi => (partner.mp hi).2.1
    linarith only [hs,h,mass_diff inst.val hsub,mass_erase inst.val t.hb,
      r.thin _ (partner.mp t.hb).2.1]
  obtain ⟨v,hv,hp,tv⟩ := r.pair t.first.mem (partner.mp t.hc).2.1
    t.ca.symm (partner.mp t.hc).2.2
  obtain ⟨w,ev,hw,ha⟩ := Z.through (gRates inst) hv tv
  obtain ⟨A,e⟩ := Z.blast ev
  have hb : b ∉ w.items := by
    have hsub : v.items ⊆ ({a,b,c} : Finset I) := by
      rw [tv.eq]
      exact insert_subset (mem_insert_self _ _) (singleton_subset_iff.mpr (by simp))
    exact Z.restriction (gRates inst) (.refl _) (t.tri r) hp hsub ev tv.right hw tv.card
      b (by simp) t.cb.symm
  obtain ⟨j,hj,hjw⟩ := missed r t h4 e.shot hp tv hw hE
  have hcj := t.small r h4 hj (fun he => hjw (he.symm ▸ hw))
  obtain ⟨B,u,z,k,hq,tu,hz,hna⟩ := next_spoke (gRates inst) r e.shot hp tv hw ha
    t.first.mem (mem_erase.mp hj).2 hjw
  have hnb := misses_b r t e.shot tv hw k tu hq hj hz
  exact finish_three r t e.shot hp tv hw ha hb k hq tu hz hna hnb hcj (t.third.le _ hj)

end First

theorem first_triangle {Z : StoppedState inst Q (g inst)} (r : Residual Z q S)
    (t : HasFamily Z.A q S 3) (h4 : ¬HasFamily Z.A q S 4) : mass inst.val S < 3 := by
  by_contra! hs
  have hn : S.Nonempty := by
    by_contra! he
    rw [he,mass_empty] at hs
    norm_num at hs
  obtain ⟨a,ha⟩ := largest inst hn
  obtain ⟨b,c,ht⟩ := top_three ha t
  rcases lt_or_ge (mass inst.val (S \ partners inst S a)) 1 with h|h
  · exact First.small_base r ht h4 hs h
  exact First.large_base r ht hs h

/-! Triangle-free residuals. A first spoke through a largest partner
leaves less than one unit of partner value in its neighbor. -/
section Free
variable {Z : StoppedState inst Q φ}

private theorem mass_positive (ht : 0 < mass inst.val T) : T.Nonempty := by
  by_contra! h
  rw [h,mass_empty] at ht
  exact lt_irrefl _ ht

private theorem free_spokes {b₀ : ℝ} (hr : Rates inst φ) (r : Residual Z q S)
    (ht : ¬HasFamily Z.A q S 3) (ha : a ∈ S) (hs : 1 < mass inst.val (partners inst S a))
    (hp : ∀ (z : Bundle inst 1) (i : I), i ∈ z.items → mass φ (z.items.erase i) ≤ b₀)
    (hl : ∀ w : Bundle inst 1, 3 ≤ w.items.card → φ a + mass φ w.items + b₀ ≤ 26) :
    ∃ b c A B v w u z, Largest inst (partners inst S a) b ∧ c ∈ partners inst S a ∧ c ≠ b ∧
      Shot Z.A A v w ∧ v.player = q ∧ Pair v a b ∧ b ∈ w.items ∧ a ∉ w.items ∧
      mass inst.val (partners inst S a ∩ w.items) < 1 ∧
      Shot A B u z ∧ u.player = q ∧ Pair u a c ∧ c ∈ z.items ∧ a ∉ z.items := by
  obtain ⟨b,hb⟩ := largest inst (mass_positive (lt_trans (by norm_num) hs))
  obtain ⟨hn,hb',hab⟩ := partner.mp hb.mem
  obtain ⟨v,hv,hq,tv⟩ := r.pair ha hb' hn.symm hab
  obtain ⟨w,ev,hw,hna⟩ := Z.through hr hv tv
  obtain ⟨A,e⟩ := Z.blast ev
  have hm : mass inst.val (partners inst S a ∩ w.items) < 1 := by
    by_contra! h
    have he := w.eq_of_ge inter_subset_right h
    have hsub : w.items ⊆ partners inst S a := he.le.trans inter_subset_left
    have h3 : 3 ≤ w.items.card := by
      by_contra! hc
      have h2 := (Z.ready.thin _ ev.right).card
      obtain ⟨j,tj⟩ := pair_of_two (by omega) hw
      exact (partner_small r ht ha hb.mem (hsub tj.right) tj.ne).not_ge tj.ge
    have hsub' : partners inst S a ⊆ S := fun _ hi => (partner.mp hi).2.1
    apply h.not_gt
    apply inter_bound hr (r.sub hsub') e.shot hq hp
    rw [tv.union hw]
    linarith only [hr.nn.insert a w.items,hl w h3]
  obtain ⟨c,hc⟩ := mass_positive (show 0 < mass inst.val (partners inst S a \ w.items) by
    linarith only [hm,hs,mass_split inst.val (partners inst S a) w.items])
  obtain ⟨hc,hcw⟩ := mem_sdiff.mp hc
  obtain ⟨B,u,z,f,hp',tu,hz,haz⟩ := next_spoke hr r e.shot hq tv hw hna ha hc hcw
  exact ⟨b,c,A,B,v,w,u,z,hb,hc,fun h => hcw (h.symm ▸ hw),e.shot,hq,tv,hw,hna,hm,
    f,hp',tu,hz,haz⟩

private theorem small_partner (r : Residual Z q S) (ht : ¬HasFamily Z.A q S 3)
    (ha : a ∈ S) (hs : 1 < mass inst.val (partners inst S a)) :
    ∃ c ∈ partners inst S a, inst.val c ≤ 1 / 2 := by
  obtain ⟨b,hb⟩ := largest inst (mass_positive (lt_trans (by norm_num) hs))
  obtain ⟨c,hc⟩ := mass_positive (show 0 < mass inst.val ((partners inst S a).erase b) by
    linarith only [hs,mass_erase inst.val hb.mem,r.thin b (partner.mp hb.mem).2.1])
  obtain ⟨hn,hc⟩ := mem_erase.mp hc
  exact ⟨c,hc,by linarith only [hb.le _ hc,partner_small r ht ha hb.mem hc hn.symm]⟩
end Free

namespace First
variable {Z : StoppedState inst Q (g inst)}

private theorem big_private_cost (hc : 3 ≤ v.items.card) (ha : a ∈ v.items)
    (e : A.Adj v w) :
    mass (g inst) (v.items ∪ w.items) ≤ g inst a + 161 / 10 * (1 - inst.val a) + s := by
  have hp := v.private_le_size ha (by decide : 2 ≤ 2) (by rw [card_erase_of_mem ha]; omega)
  norm_num at hp
  linarith only [hp,gAdd e,mass_erase (g inst) ha,gScale inst (v.items.erase a)]

private theorem free_large_base (r : Residual Z q S) (ht : ¬HasFamily Z.A q S 3)
    (ha : Largest inst S a) (hx : 7 / 8 ≤ inst.val a) (hs : 3 ≤ mass inst.val S)
    (hb : 1 ≤ mass inst.val (S \ partners inst S a)) : False := by
  obtain ⟨v,hv,hp,hva,hc,_⟩ := r.base ha hb
  obtain ⟨w,ev,hn⟩ := Z.miss (gRates inst) hv a
  obtain ⟨A,e⟩ := Z.blast ev
  have hg : mass (g inst) (v.items ∪ w.items) ≤ 157 / 10 := by
    linarith only [big_private_cost hc hva ev,hx,g_δ inst a,δ_bounds.2,s_bounds.2]
  have hm := inter_bound (gRates inst) r e.shot hp (fun _ _ hh => gPrivate hh)
    (by linarith only [hg,s_bounds.2])
  let D := S \ w.items
  have rd : Residual Z q D := r.sub sdiff_subset
  have hd : 2 < mass inst.val D := by
    linarith only [hm,hs,mass_split inst.val S w.items]
  have ha' : Largest inst D a := ha.sub sdiff_subset (mem_sdiff.mpr ⟨ha.mem,hn⟩)
  have hl := mem_union_left w.items hva
  by_cases h1 : 1 ≤ mass inst.val (D \ partners inst D a)
  · obtain ⟨u,hu,hq,hua,h3,_,_,_,pr⟩ := rd.base ha' h1
    have hu' := e.shot.keep hu (hq.trans hp.symm)
      (fun _ hi => (mem_sdiff.mp (mem_sdiff.mp (pr.sub hi)).1).2)
    obtain ⟨B,z,f⟩ := force hu'
    linarith only [Z.two (gNN inst) (e.batch.trans f.batch),hg,hx,s_bounds.2,
      (gNN inst).shared hl (mem_union_left z.items hua),big_private_cost h3 hua f.adj]
  have hd' : ¬HasFamily Z.A q D 3 := by
    rintro ⟨K,hk,h3,tf⟩
    exact ht ⟨K,hk.trans sdiff_subset,h3,tf⟩
  have sub : partners inst D a ⊆ D := fun _ hi => (partner.mp hi).2.1
  obtain ⟨c,hc,hc'⟩ := small_partner rd hd' ha'.mem
    (by linarith only [h1,hd,mass_diff inst.val sub])
  obtain ⟨hn',hc,hac⟩ := partner.mp hc
  obtain ⟨u,hu,hq,tu⟩ := rd.pair ha'.mem hc hn'.symm hac
  have hu' := e.shot.keep hu (hq.trans hp.symm) (by
    intro i hi
    rcases tu.mem.mp hi with rfl|rfl
    · exact hn
    exact (mem_sdiff.mp hc).2)
  obtain ⟨B,z,f,hz⟩ := Z.direction (gRates inst) e.batch.run.sub hu' tu
  rcases hz with ⟨hz,_⟩ | ⟨hz,_,om⟩
  · have h2 := Z.two (gNN inst) (e.batch.trans f.batch)
    have h3 := (gNN inst).shared hl (mem_union_left z.items tu.left)
    rw [tu.union hz] at h2 h3
    linarith only [hg,h2,h3,(gNN inst).insert a z.items,small_cost hz hc']
  linarith only [Z.two (gNN inst) (e.batch.trans om),hg,(gNN inst).extra hl hz,
    gPrivateBig hz (by linarith only [hx]),H_bounds.2]

private theorem free_spoke_end (r : Residual Z q S) (ht : ¬HasFamily Z.A q S 3)
    (ha : a ∈ S) (hs : 2 < mass inst.val (partners inst S a)) : False := by
  obtain ⟨b,c,A,B,v,w,u,z,hb,hc,hn,e,hp,tv,hw,haw,hm,f,hq,tu,hz,haz⟩ :=
    free_spokes (gRates inst) r ht ha (by linarith only [hs]) (fun _ _ hi => gPrivate hi)
      (fun w hc => by linarith only [g_H inst a,gLarge hc,H_bounds.2,s_bounds.2])
  have small (j) (hj : j ∈ partners inst S a) (hj' : j ≠ b) : inst.val j ≤ 1 / 2 := by
    linarith only [hb.le _ hj,partner_small r ht ha hb.mem hj hj'.symm]
  have hg : mass (g inst) (w.items ∪ z.items) ≤ 2 * H + 49 / 5 :=
    ((gNN inst).union _ _).trans (add_le_add (gBound w) (small_cost hz (small c hc hn)))
  have h2 : Batch Z.A B 2 (insert a (w.items ∪ z.items)) := by
    have h := e.batch.trans f.batch
    rw [tv.union hw,tu.union hz,insert_union,union_insert,insert_idem] at h
    exact h
  let D := partners inst S a \ w.items
  have hd : 1 < mass inst.val D := by
    linarith only [hs,hm,mass_split inst.val (partners inst S a) w.items]
  by_cases hh : D ⊆ z.items
  · have he : z.items = D := z.eq_of_ge hh hd.le
    have hsub : z.items ⊆ S := fun _ hi => (partner.mp (mem_sdiff.mp (he ▸ hi : _ ∈ D)).1).2.1
    obtain ⟨u',hu',hp',hu⟩ := r.copy hsub
    have hA := e.keep hu' (hp'.trans hp.symm) (fun _ hi =>
      (mem_sdiff.mp (show _ ∈ D by rwa [hu,he] at hi)).2)
    have hB := copy_keep (gRates inst) e.batch.run.sub f hA (hp'.trans hq.symm) hu
    obtain ⟨C,z',f'⟩ := force hB
    obtain ⟨i,hi,hi'⟩ := f'.adj.meet
    have h3 := Z.three (gNN inst) (h2.trans f'.batch)
    let U := insert a (w.items ∪ z.items)
    have hs' : u'.items ⊆ U := hu.le.trans (subset_union_right.trans (subset_insert _ _))
    rw [← union_assoc,union_eq_left.mpr hs'] at h3
    linarith only [h3,(gNN inst).extra (hs' hi) hi',gPrivate hi',s_bounds.2,
      (gNN inst).insert a (w.items ∪ z.items),hg,g_H inst a,H_bounds.2]
  obtain ⟨j,hj⟩ := sdiff_nonempty.mpr hh
  obtain ⟨hj,hjz⟩ := mem_sdiff.mp hj
  obtain ⟨hj,hjw⟩ := mem_sdiff.mp hj
  have hj' := small j hj (fun he => hjw (he.symm ▸ hw))
  obtain ⟨hja,hj,haj⟩ := partner.mp hj
  obtain ⟨u',hu',hp',tu'⟩ := r.pair ha hj hja.symm haj
  have hA := e.keep hu' (hp'.trans hp.symm) (by
    intro i hi
    rcases tu'.mem.mp hi with rfl|rfl
    · exact haw
    exact hjw)
  have hB := f.keep hA (hp'.trans hq.symm) (by
    intro i hi
    rcases tu'.mem.mp hi with rfl|rfl
    · exact haz
    exact hjz)
  have hb' : mass (g inst) (w.items ∪ z.items) ≤ 13 * (2 : ℕ) := by
    norm_num
    linarith only [hg,H_bounds.2]
  obtain ⟨C,z',f',hz',_⟩ := Z.prescribe (gRates inst) h2 hb' hB tu'
  have h3 := Z.three (gNN inst) (h2.trans f'.batch)
  rw [tu'.union hz',insert_union,union_insert,insert_idem] at h3
  linarith only [h3,(gNN inst).insert a ((w.items ∪ z.items) ∪ z'.items),
    (gNN inst).union (w.items ∪ z.items) z'.items,hg,small_cost hz' hj',g_H inst a,H_bounds.2]
end First

theorem first_triangle_free_large {Z : StoppedState inst Q (g inst)} (r : Residual Z q S)
    (ht : ¬HasFamily Z.A q S 3) (ha : Largest inst S a) (hx : 7 / 8 ≤ inst.val a) :
    mass inst.val S < 3 := by
  by_contra! hs
  rcases le_or_gt 1 (mass inst.val (S \ partners inst S a)) with hb|hb
  · exact First.free_large_base r ht ha hx hs hb
  have hsub : partners inst S a ⊆ S := fun _ hi => (partner.mp hi).2.1
  exact First.free_spoke_end r ht ha.mem (by linarith only [hs,hb,mass_diff inst.val hsub])

namespace Second
variable {Z : StoppedState inst Q (h inst)}

private theorem first_private (hi : i ∈ w.items) (hx : 21 / 50 ≤ inst.val i) :
    mass (h inst) (w.items.erase i) ≤ 63 / 10 := by
  by_cases hc : 3 ≤ (w.items.erase i).card
  · have ht := w.private_le_size hi (by decide : 2 ≤ 3) hc
    norm_num at ht
    linarith only [ht,hx,hScale inst (w.items.erase i)]
  have ht := hAff inst (show (w.items.erase i).card ≤ 2 by omega)
  norm_num at ht
  linarith only [ht,w.drop hi,L_bounds.2]

private theorem second_private (hi : i ∈ w.items) (hx : 6 / 25 ≤ inst.val i) :
    mass (h inst) (w.items.erase i) ≤ 27 / 4 := by
  by_cases hc : 5 ≤ (w.items.erase i).card
  · have ht := w.private_le_size hi (by decide : 2 ≤ 5) hc
    norm_num at ht
    linarith only [ht,hx,hScale inst (w.items.erase i)]
  have ht := hAff inst (show (w.items.erase i).card ≤ 4 by omega)
  norm_num at ht
  linarith only [ht,w.drop hi,L_bounds.2]

private theorem spokes (r : Residual Z q S) (ht : ¬HasFamily Z.A q S 3)
    (ha : a ∈ S) (hs : 1 < mass inst.val (partners inst S a)) : False := by
  have hcap := h_cap (r.thin a ha)
  unfold K₁ at hcap
  obtain ⟨b,c,A,B,v,w,u,z,hb,hc,hn,e,_,tv,hw,_,_,f,_,tu,hz,_⟩ :=
    free_spokes (hRates inst) r ht ha hs (fun _ _ hi => hPrivate hi)
      (fun w hc => by linarith only [hcap,hLarge hc,L_bounds.2])
  have hbc := partner_small r ht ha hb.mem hc hn.symm
  have hm : 26 < 6 + 3 * L + 6 * (inst.val b + inst.val c) +
      mass (h inst) (w.items.erase b) + mass (h inst) (z.items.erase c) := by
    linarith only [spokes_cost (hRates inst) e tv hw f tu hz,hcap,h_L inst b,h_L inst c,
      mass_erase (h inst) hw,mass_erase (h inst) hz]
  by_cases h1 : inst.val b + inst.val c ≤ 21 / 25
  · linarith only [hm,h1,hPrivate hw,hPrivate hz,L_bounds.2]
  by_cases h2 : 3 / 5 ≤ inst.val b
  · have hp := hPrivateBig hw h2 (Z.ready.thin _ e.adj.right)
    unfold K₁ at hp
    linarith only [hm,hbc,hp,hPrivate hz,L_bounds.2]
  have hp := first_private hw (by linarith only [h1,hb.le _ hc])
  have hp' := second_private hz (by linarith only [h1,h2])
  linarith only [hm,hbc,hp,hp',L_bounds.2]

private theorem larger_cost (hc : 3 ≤ v.items.card) (ha : a ∈ v.items) (e : A.Adj v w) :
    mass (h inst) (v.items ∪ w.items) ≤ h inst a + 71 / 5 * (1 - inst.val a) + 71 / 10 := by
  have hp := v.private_le_size ha (by decide : 2 ≤ 2) (by rw [card_erase_of_mem ha]; omega)
  norm_num at hp
  linarith only [hp,hAdd e,mass_erase (h inst) ha,hScale inst (v.items.erase a)]

private theorem larger_affine (hc : 3 ≤ v.items.card) (ha : a ∈ v.items) (e : A.Adj v w) :
    mass (h inst) (v.items ∪ w.items) ≤ h inst a + 12 * (1 - inst.val a) + 2 * L + 71 / 10 := by
  by_cases h3 : 3 ≤ (v.items.erase a).card
  · have ht := v.private_le_size ha (by decide : 2 ≤ 3) h3
    norm_num at ht
    linarith only [ht,hAdd e,mass_erase (h inst) ha,hScale inst (v.items.erase a),
      v.item_lt (by omega) ha,L_bounds.1]
  have he : (v.items.erase a).card = 2 := by rw [card_erase_of_mem ha] at *; omega
  have ht := v.private_le_size ha (by decide : 2 ≤ 2) he.ge
  have hg := hAff inst he.le
  norm_num at ht hg
  linarith only [ht,hg,hAdd e,mass_erase (h inst) ha]

private theorem pair_cost (tu : Pair u a y) (hx : 81 / 100 ≤ inst.val a)
    (hy : inst.val y ≤ inst.val a) (e : A.Adj u z) (hz : Thin inst z.items) :
    mass (h inst) (u.items ∪ z.items) ≤ h inst a + (6 * inst.val a + L) + K₁ := by
  rcases tu.side e with h'|h'
  · have he := (hNN inst).extra tu.left h'
    rw [tu.sum] at he
    linarith only [he,hPrivateBig h' (by linarith only [hx]) hz,h_L inst y,hy]
  rw [tu.union h']
  apply ((hNN inst).insert _ _).trans
  by_cases hc : 3 ≤ z.items.card
  · unfold K₁
    linarith only [hLarge hc,hx,L_bounds.1]
  have h2 := hz.card
  obtain ⟨j,tj⟩ := pair_of_two (by omega) h'
  rw [tj.sum]
  linarith only [h_cap (hz _ tj.right),h_L inst y,hy]

private theorem prefix_case (r : Residual Z q S) (ha : Largest inst S a)
    (hx : 81 / 100 ≤ inst.val a) (hs : 2 ≤ mass inst.val S)
    (hb : 1 ≤ mass inst.val (S \ partners inst S a)) : False := by
  obtain ⟨v,hv,hp,hva,hc,_⟩ := r.base ha hb
  obtain ⟨w,ev,hn⟩ := Z.miss (hRates inst) hv a
  obtain ⟨A,e⟩ := Z.blast ev
  have hg := larger_cost hc hva ev
  have hm := inter_bound (hRates inst) r e.shot hp (fun _ _ hh => hPrivate hh)
    (by linarith only [hg,hx,h_L inst a,L_bounds.2])
  have hd : 1 ≤ mass inst.val (S \ w.items) := by
    linarith only [hm,hs,mass_split inst.val S w.items]
  have ha' := ha.sub sdiff_subset (mem_sdiff.mpr ⟨ha.mem,hn⟩)
  obtain ⟨u,hu,hq,hua,_,_,pr⟩ := (r.sub sdiff_subset).prefix hd ha'
  have hu' := e.shot.keep hu (hq.trans hp.symm) (fun _ hi => (mem_sdiff.mp (pr.sub hi)).2)
  obtain ⟨B,z,f⟩ := force hu'
  have h2 := Z.two (hNN inst) (e.batch.trans f.batch)
  have he := (hNN inst).shared (mem_union_left w.items hva) (mem_union_left z.items hua)
  by_cases h3 : 3 ≤ u.items.card
  · linarith only [h2,he,hg,larger_cost h3 hua f.adj,h_L inst a,hx,L_bounds.2]
  have hcard := (Z.ready.thin _ hu).card
  obtain ⟨y,tu⟩ := pair_of_two (by omega) hua
  have hz := Z.ready.thin _ (e.batch.run.sub.verts f.adj.right)
  have hf := pair_cost tu hx (ha'.le _ (pr.sub tu.right)) f.adj hz
  unfold K₁ at hf
  linarith only [h2,he,larger_affine hc hva ev,hf,h_L inst a,L_bounds.2]
end Second

theorem second_triangle_free {Z : StoppedState inst Q (h inst)} (r : Residual Z q S)
    (ht : ¬HasFamily Z.A q S 3) (ha : Largest inst S a) (hx : 81 / 100 ≤ inst.val a) :
    mass inst.val S < 2 := by
  by_contra! hs
  rcases le_or_gt 1 (mass inst.val (S \ partners inst S a)) with hb|hb
  · exact Second.prefix_case r ha hx hs hb
  have hsub : partners inst S a ⊆ S := fun _ hi => (partner.mp hi).2.1
  exact Second.spokes r ht ha.mem (by linarith only [hs,hb,mass_diff inst.val hsub])

/-! The finite schedule includes the crossing time of every subset, even
when unrelated subsets give the same time. The order is strict after sorting. -/

def times (inst : Instance P I) : Finset ℝ :=
  {0, d, τ, 1 / 6} ∪
    ((univ : Finset (Finset I)).image (fun S => mass inst.val S - 1)).filter
      (fun t => 0 < t ∧ t < 1 / 6)

def schedule (inst : Instance P I) : List ℝ := (times inst).sort (· ≤ ·)

theorem schedule_sorted (inst : Instance P I) : (schedule inst).Pairwise (· < ·) :=
  (times inst).sortedLT_sort.pairwise

theorem schedule_mem_zero (inst : Instance P I) : (0 : ℝ) ∈ schedule inst := by
  rw [schedule,mem_sort,times]
  exact mem_union_left _ (by simp)
theorem schedule_mem_d (inst : Instance P I) : d ∈ schedule inst := by
  rw [schedule,mem_sort,times]
  exact mem_union_left _ (by simp)
theorem schedule_mem_tau (inst : Instance P I) : τ ∈ schedule inst := by
  rw [schedule,mem_sort,times]
  exact mem_union_left _ (by simp)
theorem schedule_mem_sixth (inst : Instance P I) : (1 / 6 : ℝ) ∈ schedule inst := by
  rw [schedule,mem_sort,times]
  exact mem_union_left _ (by simp)

theorem schedule_mem_subset (inst : Instance P I) (S : Finset I)
    (hs : 0 < mass inst.val S - 1) (hs' : mass inst.val S - 1 < 1 / 6) :
    mass inst.val S - 1 ∈ schedule inst := by
  rw [schedule,mem_sort,times]
  exact mem_union_right _ (mem_filter.mpr ⟨mem_image.mpr ⟨S,mem_univ _,rfl⟩,hs,hs'⟩)

theorem schedule_range (inst : Instance P I) (t : ℝ) (ht : t ∈ schedule inst) :
    0 ≤ t ∧ t ≤ 1 / 6 := by
  rw [schedule,mem_sort,times] at ht
  rcases mem_union.mp ht with h|h
  · simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl <;> constructor <;> linarith [d_pos,d_lt_tau,tau_lt_sixth]
  exact ⟨(mem_filter.mp h).2.1.le,(mem_filter.mp h).2.2.le⟩

theorem schedule_ne_nil (inst : Instance P I) : schedule inst ≠ [] :=
  List.ne_nil_of_mem (schedule_mem_zero inst)

abbrev Idx (inst : Instance P I) := Fin (schedule inst).length

def idx0 (inst : Instance P I) : Idx inst :=
  ⟨0,List.length_pos_iff.mpr (schedule_ne_nil inst)⟩
def idxLast (inst : Instance P I) : Idx inst :=
  ⟨(schedule inst).length - 1,by
    have := List.length_pos_iff.mpr (schedule_ne_nil inst)
    omega⟩
def idxTau (inst : Instance P I) : Idx inst :=
  (List.mem_iff_get.mp (schedule_mem_tau inst)).choose
def idxD (inst : Instance P I) : Idx inst :=
  (List.mem_iff_get.mp (schedule_mem_d inst)).choose

theorem idx0_le (j : Idx inst) : idx0 inst ≤ j := Nat.zero_le _
theorem le_idxLast (j : Idx inst) : j ≤ idxLast inst := by
  rw [Fin.le_iff_val_le_val]
  unfold idxLast
  simp only
  omega

theorem schedule_mono {i j : Idx inst} (hij : i ≤ j) :
    (schedule inst)[i] ≤ (schedule inst)[j] :=
  (times inst).sortedLT_sort.strictMono_get.monotone hij

theorem schedule_at_zero (inst : Instance P I) : (schedule inst)[idx0 inst] = 0 := by
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp (schedule_mem_zero inst)
  exact le_antisymm ((schedule_mono (idx0_le j)).trans_eq hj)
    (schedule_range inst _ (List.getElem_mem (idx0 inst).isLt)).1
theorem schedule_at_last (inst : Instance P I) : (schedule inst)[idxLast inst] = 1 / 6 := by
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp (schedule_mem_sixth inst)
  exact le_antisymm (schedule_range inst _ (List.getElem_mem (idxLast inst).isLt)).2
    (hj.symm.le.trans (schedule_mono (le_idxLast j)))
theorem schedule_at_tau (inst : Instance P I) : (schedule inst)[idxTau inst] = τ :=
  (List.mem_iff_get.mp (schedule_mem_tau inst)).choose_spec
theorem schedule_at_d (inst : Instance P I) : (schedule inst)[idxD inst] = d :=
  (List.mem_iff_get.mp (schedule_mem_d inst)).choose_spec

theorem schedule_head (inst : Instance P I) : ∃ hne, (schedule inst).head hne = 0 := by
  refine ⟨schedule_ne_nil inst,?_⟩
  rw [List.head_eq_getElem]
  exact schedule_at_zero inst

theorem schedule_last (inst : Instance P I) : ∃ hne, (schedule inst).getLast hne = 1 / 6 := by
  refine ⟨schedule_ne_nil inst,?_⟩
  rw [List.getLast_eq_getElem]
  exact schedule_at_last inst

/-! A ledger records the cumulative cost and legal run ending at one stop.
An extension preserves every old payment. -/

structure Ledger (Q : Finset P) (A : State inst) (φ : I → ℝ) where
  stop : StoppedState inst Q φ
  count : ℕ
  run : Run A stop.A count
  paid : I → ℝ
  cost : mass paid stop.W ≤ 13 * count
  outside : ∀ i ∉ stop.W, paid i = 0

namespace Ledger
variable {ψ χ : I → ℝ}

structure Extends (X : Ledger Q A φ) (Y : Ledger Q A ψ) : Prop where
  sub : State.Sub X.stop.A Y.stop.A
  cover : X.stop.W ⊆ Y.stop.W
  stable : ∀ i ∈ X.stop.W, Y.paid i = X.paid i

structure Step (X : Ledger Q A φ) (Y : Ledger Q A ψ) : Prop extends Extends X Y where
  phase_run : ∃ n, Run X.stop.A Y.stop.A n ∧ Y.count = X.count + n ∧
    mass ψ (Y.stop.W \ X.stop.W) ≤ 13 * n
  fresh : ∀ i ∈ Y.stop.W \ X.stop.W, Y.paid i = ψ i

theorem Extends.refl (X : Ledger Q A φ) : Extends X X :=
  ⟨.refl _,Subset.rfl,fun _ _ => rfl⟩

theorem Extends.trans {X : Ledger Q A φ} {Y : Ledger Q A ψ} {Z : Ledger Q A χ}
    (h : Extends X Y) (h' : Extends Y Z) : Extends X Z :=
  ⟨h.sub.trans h'.sub,h.cover.trans h'.cover,
    fun i hi => (h'.stable i (h.cover hi)).trans (h.stable i hi)⟩

private theorem start (φ : I → ℝ) (hr : Ready Q A ∅) :
    ∃ X : Ledger Q A φ, ∀ i ∈ X.stop.W, X.paid i = φ i := by
  obtain ⟨Z,n,run,_,cost⟩ := phase φ hr
  rw [sdiff_empty] at cost
  let pay := fun i => if i ∈ Z.W then φ i else 0
  have he : mass pay Z.W = mass φ Z.W := sum_congr rfl fun i hi => by simp [pay,hi]
  exact ⟨⟨Z,n,run,pay,he.le.trans cost,fun i hi => by simp [pay,hi]⟩,fun i hi => by
    change i ∈ Z.W at hi
    exact ite_eq_left hi⟩

private theorem advance (X : Ledger Q A φ) (ψ : I → ℝ) :
    ∃ Y : Ledger Q A ψ, Step X Y := by
  obtain ⟨Z,n,run,cover,cost⟩ := phase ψ X.stop.ready
  let pay := fun i => if i ∈ X.stop.W then X.paid i else if i ∈ Z.W then ψ i else 0
  have stable (i) (hi : i ∈ X.stop.W) : pay i = X.paid i := by simp [pay,hi]
  have fresh (i) (hi : i ∈ Z.W \ X.stop.W) : pay i = ψ i := by
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    simp [pay,hi,hn]
  have outside (i) (hi : i ∉ Z.W) : pay i = 0 := by
    have hn : i ∉ X.stop.W := fun h => hi (cover h)
    simp [pay,hi,hn]
  have budget : mass pay Z.W ≤ 13 * ((X.count + n : ℕ) : ℝ) := by
    have he : mass pay X.stop.W = mass X.paid X.stop.W := sum_congr rfl stable
    have hf : mass pay (Z.W \ X.stop.W) = mass ψ (Z.W \ X.stop.W) := sum_congr rfl fresh
    rw [Nat.cast_add]
    linarith only [he,hf,cost,X.cost,mass_diff pay cover]
  exact ⟨⟨Z,X.count+n,X.run.trans run,pay,budget,outside⟩,
    ⟨⟨run.sub,cover,stable⟩,⟨n,run,rfl,cost⟩,fresh⟩⟩

/-- Induct on the length, always starting the tail in the actual preceding stop. -/
private theorem chain (X : Ledger Q A φ) {m : ℕ} (prices : Fin m → I → ℝ) :
    ∃ Y : ∀ j, Ledger Q A (prices j),
      (∀ j, j.val = 0 → Step X (Y j)) ∧
      (∀ i j, j.val = i.val + 1 → Step (Y i) (Y j)) := by
  induction m generalizing φ with
  | zero =>
    exact ⟨fun j => Fin.elim0 j,fun j => Fin.elim0 j,fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨Z,hz⟩ := X.advance (prices 0)
    obtain ⟨Y,h0,hs⟩ := ih Z (fun j => prices j.succ)
    refine ⟨Fin.cases (motive := fun j => Ledger Q A (prices j)) Z Y,?_,?_⟩
    · intro j hj
      have he : j = 0 := Fin.ext hj
      subst j
      exact hz
    intro i j
    cases j using Fin.cases with
    | zero => simp
    | succ j =>
      cases i using Fin.cases with
      | zero =>
        intro hj
        exact h0 j (by simpa using hj)
      | succ i =>
        intro hj
        exact hs i j (by simpa using hj)
end Ledger

/-- A witness records every intermediate stop with its actual active price. -/
structure PhasesV3 (Q : Finset P) (A : State inst) where
  first : Ledger Q A (g inst)
  second : Ledger Q A (h inst)
  linear : ∀ j : Idx inst, Ledger Q A (lin (schedule inst)[j] inst)
  start : ∀ i ∈ first.stop.W, first.paid i = g inst i
  stepH : Ledger.Step first second
  step0 : Ledger.Step second (linear (idx0 inst))
  stepLin : ∀ i j, j.val = i.val + 1 → Ledger.Step (linear i) (linear j)

theorem run_phases_v3 (h : Ready Q A ∅) : Nonempty (PhasesV3 Q A) := by
  obtain ⟨X,hx⟩ := Ledger.start (g inst) h
  obtain ⟨Y,hy⟩ := X.advance (V3.h inst)
  obtain ⟨Z,h0,hs⟩ := Y.chain (fun j : Idx inst => lin (schedule inst)[j] inst)
  exact ⟨⟨X,Y,Z,hx,hy,h0 _ rfl,hs⟩⟩

/-- Use the same stopped state after rewriting its price. -/
def reprice {ψ : I → ℝ} (Z : StoppedState inst Q φ) (e : φ = ψ) : StoppedState inst Q ψ :=
  e ▸ Z

theorem reprice_A {ψ : I → ℝ} (Z : StoppedState inst Q φ) (e : φ = ψ) :
    (reprice Z e).A = Z.A := by cases e; rfl
theorem reprice_W {ψ : I → ℝ} (Z : StoppedState inst Q φ) (e : φ = ψ) :
    (reprice Z e).W = Z.W := by cases e; rfl

theorem residual_up {ψ : I → ℝ} {X : StoppedState inst Q φ} {Y : StoppedState inst Q ψ}
    (h : X.W ⊆ Y.W) (r : Residual Y q S) : Residual X q S :=
  ⟨r.label,r.wants,r.thin,disjoint_of_subset_right h r.free⟩

theorem idx_induction {motive : Idx inst → Prop} (h0 : motive (idx0 inst))
    (hs : ∀ i j, j.val = i.val + 1 → motive i → motive j) (j : Idx inst) : motive j := by
  obtain ⟨n,hn⟩ := j
  induction n with
  | zero => exact h0
  | succ n ih =>
    have h : n < (schedule inst).length := by omega
    exact hs ⟨n,h⟩ _ rfl (ih h)

namespace PhasesV3
variable (ph : PhasesV3 Q A)

def stG : StoppedState inst Q (g inst) := ph.first.stop
def stH : StoppedState inst Q (h inst) := ph.second.stop
def stLin (j : Idx inst) : StoppedState inst Q (lin (schedule inst)[j] inst) :=
  (ph.linear j).stop

theorem last_price (inst : Instance P I) :
    lin (schedule inst)[idxLast inst] inst = f rationalParams inst := by
  rw [schedule_at_last,lin_sixth]

def stLast : StoppedState inst Q (f rationalParams inst) :=
  reprice (ph.stLin (idxLast inst)) (last_price inst)

theorem stLast_eq : ph.stLast = reprice (ph.stLin (idxLast inst)) (last_price inst) := rfl

theorem lin_last_W : (ph.stLin (idxLast inst)).W = ph.stLast.W :=
  (reprice_W _ (last_price inst)).symm
theorem lin_last_A : (ph.stLin (idxLast inst)).A = ph.stLast.A :=
  (reprice_A _ (last_price inst)).symm

theorem lin_extends {i j : Idx inst} (hij : i ≤ j) :
    Ledger.Extends (ph.linear i) (ph.linear j) := by
  induction j using idx_induction with
  | h0 =>
    have he := le_antisymm hij (idx0_le _)
    subst i
    exact .refl _
  | hs u v huv ih =>
    rcases hij.eq_or_lt with he|hl
    · subst i
      exact .refl _
    have h : i.val < v.val := hl
    rw [huv] at h
    exact (ih (Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ h))).trans
      (ph.stepLin u v huv).toExtends

theorem g_h_cover : ph.stG.W ⊆ ph.stH.W := ph.stepH.cover
theorem h_lin0_cover : ph.stH.W ⊆ (ph.stLin (idx0 inst)).W := ph.step0.cover
theorem lin_cover {i j : Idx inst} (hij : i ≤ j) : (ph.stLin i).W ⊆ (ph.stLin j).W :=
  (ph.lin_extends hij).cover
theorem h_lin_cover (j : Idx inst) : ph.stH.W ⊆ (ph.stLin j).W :=
  ph.h_lin0_cover.trans (ph.lin_cover (idx0_le _))
theorem lin_last_cover (j : Idx inst) : (ph.stLin j).W ⊆ ph.stLast.W := by
  rw [← ph.lin_last_W]
  exact ph.lin_cover (le_idxLast _)
theorem h_last_cover : ph.stH.W ⊆ ph.stLast.W :=
  ph.h_lin0_cover.trans (ph.lin_last_cover _)
theorem g_last_cover : ph.stG.W ⊆ ph.stLast.W := ph.g_h_cover.trans ph.h_last_cover

theorem start_sub : State.Sub A ph.stG.A := ph.first.run.sub
theorem g_h_sub : State.Sub ph.stG.A ph.stH.A := ph.stepH.sub
theorem h_lin0_sub : State.Sub ph.stH.A (ph.stLin (idx0 inst)).A := ph.step0.sub
theorem lin_sub {i j : Idx inst} (hij : i ≤ j) : State.Sub (ph.stLin i).A (ph.stLin j).A :=
  (ph.lin_extends hij).sub
theorem h_lin_sub (j : Idx inst) : State.Sub ph.stH.A (ph.stLin j).A :=
  ph.h_lin0_sub.trans (ph.lin_sub (idx0_le _))
theorem lin_last_sub (j : Idx inst) : State.Sub (ph.stLin j).A ph.stLast.A := by
  rw [← ph.lin_last_A]
  exact ph.lin_sub (le_idxLast _)
theorem h_last_sub : State.Sub ph.stH.A ph.stLast.A :=
  ph.h_lin0_sub.trans (ph.lin_last_sub _)
theorem g_last_sub : State.Sub ph.stG.A ph.stLast.A := ph.g_h_sub.trans ph.h_last_sub

def N : ℕ := (ph.linear (idxLast inst)).count
def pricePaid : I → ℝ := (ph.linear (idxLast inst)).paid

theorem run : Run A ph.stLast.A ph.N := by
  rw [← ph.lin_last_A]
  exact (ph.linear (idxLast inst)).run

theorem paid_le : mass ph.pricePaid ph.stLast.W ≤ 13 * ph.N := by
  rw [← ph.lin_last_W]
  exact (ph.linear (idxLast inst)).cost

theorem pricePaid_outside (i : I) (hi : i ∉ ph.stLast.W) : ph.pricePaid i = 0 := by
  rw [← ph.lin_last_W] at hi
  exact (ph.linear (idxLast inst)).outside i hi

theorem pricePaid_at_lin (j : Idx inst) (i : I) (hi : i ∈ (ph.stLin j).W) :
    ph.pricePaid i = (ph.linear j).paid i :=
  (ph.lin_extends (le_idxLast j)).stable i hi

theorem pricePaid_at_second (i : I) (hi : i ∈ ph.stH.W) :
    ph.pricePaid i = ph.second.paid i :=
  (ph.pricePaid_at_lin _ i (ph.h_lin0_cover hi)).trans (ph.step0.stable i hi)

theorem pricePaid_at_g (i : I) (hi : i ∈ ph.stG.W) : ph.pricePaid i = g inst i :=
  (ph.pricePaid_at_second i (ph.g_h_cover hi)).trans
    ((ph.stepH.stable i hi).trans (ph.start i hi))

theorem pricePaid_at_h (i : I) (hi : i ∈ ph.stH.W \ ph.stG.W) : ph.pricePaid i = h inst i :=
  (ph.pricePaid_at_second i (mem_sdiff.mp hi).1).trans (ph.stepH.fresh i hi)

theorem pricePaid_at_lin0 (i : I) (hi : i ∈ (ph.stLin (idx0 inst)).W \ ph.stH.W) :
    ph.pricePaid i = lin 0 inst i := by
  have he := (ph.pricePaid_at_lin _ i (mem_sdiff.mp hi).1).trans (ph.step0.fresh i hi)
  rw [schedule_at_zero] at he
  exact he

theorem pricePaid_at_step (j : Idx inst) (hj : 0 < j.val) (i : I)
    (hi : i ∈ (ph.stLin j).W \ (ph.stLin ⟨j.val - 1,by omega⟩).W) :
    ph.pricePaid i = lin (schedule inst)[j] inst i :=
  (ph.pricePaid_at_lin j i (mem_sdiff.mp hi).1).trans
    ((ph.stepLin ⟨j.val - 1,by omega⟩ j (by simp; omega)).fresh i hi)

/-- A covered item was first charged at an elevated price or at an index
no later than the current one. -/
theorem pricePaid_cases (j : Idx inst) (i : I) (hi : i ∈ (ph.stLin j).W) :
    ph.pricePaid i = g inst i ∨ ph.pricePaid i = h inst i ∨
      ∃ l ≤ j, ph.pricePaid i = lin (schedule inst)[l] inst i := by
  by_cases hg : i ∈ ph.stG.W
  · exact .inl (ph.pricePaid_at_g i hg)
  by_cases hh : i ∈ ph.stH.W
  · exact .inr (.inl (ph.pricePaid_at_h i (mem_sdiff.mpr ⟨hh,hg⟩)))
  right
  right
  induction j using idx_induction with
  | h0 =>
    exact ⟨_,le_rfl,(ph.pricePaid_at_lin _ i hi).trans
      (ph.step0.fresh i (mem_sdiff.mpr ⟨hi,hh⟩))⟩
  | hs u v huv ih =>
    by_cases hu : i ∈ (ph.stLin u).W
    · obtain ⟨l,hl,he⟩ := ih hu
      have h : u ≤ v := Fin.le_iff_val_le_val.mpr (by rw [huv]; omega)
      exact ⟨l,hl.trans h,he⟩
    exact ⟨_,le_rfl,(ph.pricePaid_at_lin _ i hi).trans
      ((ph.stepLin u v huv).fresh i (mem_sdiff.mpr ⟨hi,hu⟩))⟩

theorem pricePaid_ge_base (i : I) (hi : i ∈ ph.stLast.W) :
    6 * inst.val i ≤ ph.pricePaid i := by
  rw [← ph.lin_last_W] at hi
  have hu := inst.val_nonneg i
  rcases ph.pricePaid_cases _ i hi with hg|hh|⟨l,_,hl⟩
  · rw [hg]
    exact gPrice_lower hu ((ph.stLin _).ready.paid i hi).le
  · rw [hh]
    exact hPrice_lower hu
  rw [hl]
  have ht := schedule_range inst _ (List.getElem_mem l.isLt)
  exact linPrice_lower hu ht.1 ht.2

theorem pricePaid_nonneg : NN ph.pricePaid := by
  intro i
  by_cases hi : i ∈ ph.stLast.W
  · exact (mul_nonneg (by norm_num) (inst.val_nonneg i)).trans (ph.pricePaid_ge_base i hi)
  exact (ph.pricePaid_outside i hi).ge

theorem pricePaid_le_tau (i : I) (hi : i ∈ (ph.stLin (idxTau inst)).W) :
    13 / (2 + τ) * inst.val i ≤ ph.pricePaid i := by
  have hu := inst.val_nonneg i
  have hu' := ((ph.stLin _).ready.paid i hi).le
  rcases ph.pricePaid_cases _ i hi with hg|hh|⟨l,hle,hl⟩
  · rw [hg]
    exact gPrice_ge_tau_of_le_one hu hu'
  · rw [hh]
    exact hPrice_ge_tau_of_le_one hu hu'
  rw [hl]
  exact linPrice_ge_tau hu (schedule_range inst _ (List.getElem_mem l.isLt)).1
    ((schedule_mono hle).trans_eq (schedule_at_tau inst))

theorem pricePaid_le_d (j : Idx inst) (hj : (schedule inst)[j] ≤ d)
    (i : I) (hi : i ∈ (ph.stLin j).W) : H * inst.val i ≤ ph.pricePaid i := by
  have hu := inst.val_nonneg i
  have hu' := ((ph.stLin _).ready.paid i hi).le
  rcases ph.pricePaid_cases _ i hi with hg|hh|⟨l,hle,hl⟩
  · rw [hg]
    exact gPrice_ge_H hu hu'
  · rw [hh]
    exact hPrice_ge_H hu hu'
  rw [hl]
  exact linPrice_ge_H hu (schedule_range inst _ (List.getElem_mem l.isLt)).1
    ((schedule_mono hle).trans hj)
end PhasesV3

/-- The reduction for a player subset with the cumulative explosion count
and the terminal state at the original price f. -/
theorem stage2_reduction_v3 (Q : Finset P) (hc : CLPFeasible inst R) :
    (Q.card : WithTop ℕ) ≤ eta (initial inst Q) ∨
    ((fats inst Q).card < Q.card ∧ Nonempty (ThinCLP inst Q R) ∧
      ∃ (A : State inst) (ph : PhasesV3 Q A), Ready Q A ∅ ∧
        ((ph.stLast.A.rank + ph.N + (fats inst Q).card : ℕ) : WithTop ℕ) ≤
          eta (initial inst Q)) := by
  by_cases h : (Q.card : WithTop ℕ) ≤ eta (initial inst Q)
  · exact .inl h
  have hf := (lt_of_not_ge h).trans (WithTop.coe_lt_top _)
  obtain ⟨A,B,n,_,_,he,run,hn,hb⟩ := fat_reduction hf
  rw [he] at h ⊢
  have hq : A.rank < Q.card := WithTop.coe_lt_coe.mp (lt_of_not_ge h)
  have hd : (fats inst Q).card < Q.card := by have := run.le; omega
  obtain ⟨ph⟩ := run_phases_v3 hb
  refine .inr ⟨hd,thin_reduction hc hd,B,ph,hb,WithTop.coe_le_coe.mpr ?_⟩
  exact (Nat.add_le_add ph.run.le hn).trans run.le

end SantaClausGap.V3

