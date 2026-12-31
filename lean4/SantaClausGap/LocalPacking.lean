module

public import SantaClausGap.Batches

/-! The half-value bound of Section 3 and local packings at the terminal stop (Section 6). -/

@[expose] public section

noncomputable section
open Finset
namespace SantaClausGap
open State Column

variable {P I : Type*} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]
  {inst : Instance P I} {p : PriceParams} {a b c i j y : I} {S T K : Finset I}
  {A : State inst} {v w u : Bundle inst 1} {Q : Finset P} {q : P} {φ : I → ℝ}

/-- The half-value price condition, indexed by the same player set as the stop. -/
abbrev HalfStop (inst : Instance P I) (_Q : Finset P) (φ : I → ℝ) := Half inst φ

section HalfValue
variable {Z : StoppedState inst Q φ}

private theorem inside (r : Residual Z q S) (ht : T ⊆ S) (hm : 1 ≤ mass inst.val T) :
    ∃ v ∈ Z.A.V, v.player = q ∧ v.items ⊆ T := by
  obtain ⟨v,hv,hq,_,_,_,t⟩ := (r.sub ht).extend hm (empty_subset _) (by norm_num) (by simp)
  exact ⟨v,hv,hq,t.sub⟩

private theorem mandatory (hs : v.items ⊆ S) (hm : mass inst.val (S.erase a) < 1) :
    a ∈ v.items := by
  by_contra hn
  exact hm.not_ge (v.one.trans ((valNN inst).mono (subset_erase.mpr ⟨hs,hn⟩)))

/-- A bundle omitting a can exchange its one possible item of w for a. -/
private theorem outside_erase (h : Half inst φ) (r : Residual Z q S)
    (e : Z.A.Adj v w) (hp : v.player = q) (ha : a ∈ S) (hw : a ∉ w.items)
    (ho : mass inst.val (S \ w.items) < 1)
    (hl : ∀ j ∈ S ∩ w.items, inst.val j ≤ inst.val a) :
    mass inst.val (S.erase a) < 1 := by
  by_contra! hn
  obtain ⟨u,hu,hq,hs⟩ := inside r (erase_subset _ _) hn
  have hc := h.same_player e hu (hq.trans hp.symm)
  have ht : u.items \ w.items ⊆ (S \ w.items).erase a := by
    intro i hi
    obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
    obtain ⟨hne,hi⟩ := mem_erase.mp (hs hi)
    exact mem_erase.mpr ⟨hne,mem_sdiff.mpr ⟨hi,hi'⟩⟩
  have hb : mass inst.val (u.items ∩ w.items) ≤ inst.val a := by
    have hm := mass_const (A := u.items ∩ w.items) (fun j hj =>
      hl j (inter_subset_inter (hs.trans (erase_subset _ _)) Subset.rfl hj))
    have hc' : ((u.items ∩ w.items).card : ℝ) ≤ 1 := by exact_mod_cast hc
    exact hm.trans (mul_le_of_le_one_left (inst.val_nonneg a) hc')
  linarith only [ho,hb,u.one,(valNN inst).mono ht,mass_split inst.val u.items w.items,
    mass_erase inst.val (mem_sdiff.mpr ⟨ha,hw⟩)]

private theorem cover_partners (h : Half inst φ) (r : Residual Z q S)
    (ha : Largest inst S a) (e : Z.A.Adj v w) (hp : v.player = q)
    (hva : a ∈ v.items) (hw : a ∉ w.items) (hi : i ∈ v.items)
    (hs : inst.val a + inst.val i < 1) : partners inst S a ⊆ w.items := by
  intro j hj
  obtain ⟨hn,hj,hj'⟩ := partner.mp hj
  obtain ⟨u,hu,hq,tu⟩ := r.pair ha.mem hj hn.symm hj'
  exact h.partner_forced e hu (hq.trans hp.symm) tu hva hw hi
    (by linarith only [hs,ha.le _ hj])

theorem HalfStop.Half.triangle_free_erase (h : HalfStop inst Q φ)
    (r : Residual Z q S) (ht : ¬HasFamily Z.A q S 3) (ha : Largest inst S a) :
    mass inst.val (S.erase a) < 1 := by
  by_cases h1 : 1 ≤ mass inst.val (S \ partners inst S a)
  · obtain ⟨v,hv,hp,hva,hc,i,hai,hi,t⟩ := r.base ha h1
    obtain ⟨w,e,hw⟩ := h.through hv t.last
    have hn : a ∉ w.items := fun ha' => hai (h.unique e t.last hw hva ha')
    have hh := cover_partners h r ha e hp hva hn t.last hi
    refine outside_erase h r e hp ha.mem hn ?_ (fun j hj => ha.le j (mem_inter.mp hj).1)
    apply lt_of_le_of_lt _ (h.outside (r.sub sdiff_subset) e hp t hw hc)
    apply (valNN inst).mono
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hj,fun h' => hj' (hh h')⟩,hj'⟩
  rcases (partners inst S a).eq_empty_or_nonempty with he|⟨b,hb⟩
  · rw [he,sdiff_empty] at h1
    exact ((valNN inst).mono (erase_subset _ _)).trans_lt (lt_of_not_ge h1)
  obtain ⟨hn,hb',hv⟩ := partner.mp hb
  obtain ⟨v,hv,hp,tv⟩ := r.pair ha.mem hb' hn.symm hv
  obtain ⟨w,e,hw,hna⟩ := Z.through h.rates hv tv
  have hh : partners inst S a ⊆ w.items := by
    intro j hj
    by_cases h' : j = b
    · exact h'.symm ▸ hw
    obtain ⟨hn,hj',hj''⟩ := partner.mp hj
    obtain ⟨u,hu,hq,tu⟩ := r.pair ha.mem hj' hn.symm hj''
    exact h.pair_forced e tv hw hu (hq.trans hp.symm) tu
      (lt_of_not_ge fun hg => ht ⟨_,triangle r ha.mem hb hj (Ne.symm h') hg⟩)
  exact outside_erase h r e hp ha.mem hna
    (((valNN inst).mono (sdiff_subset_sdiff_right S hh)).trans_lt (lt_of_not_ge h1))
    (fun j hj => ha.le j (mem_inter.mp hj).1)

theorem HalfStop.Half.triangle_free_bound (h : HalfStop inst Q φ)
    (r : Residual Z q S) (ht : ¬HasFamily Z.A q S 3) (ha : Largest inst S a) :
    mass inst.val S < 1 + inst.val a := by
  linarith only [HalfStop.Half.triangle_free_erase h r ht ha,mass_erase inst.val ha.mem]

namespace Half
export SantaClausGap.HalfStop.Half (triangle_free_erase triangle_free_bound)
end Half
end HalfValue

variable {Z : StoppedState inst Q (f p inst)}

theorem val_le_dynCap (Z : StoppedState inst Q (f p inst)) (hi : i ∈ S)
    (r : Residual Z q S) : inst.val i ≤ dynCap Z.A i := by
  unfold dynCap
  split
  · exact le_rfl
  exact (r.thin i hi).le

/-- Collect a finite family of weighted columns, adding weights on repeated columns. -/
private theorem pack (T : Finset I) (g : I → Column inst) (z : I → ℝ)
    (hn : ∀ j ∈ T, 0 ≤ z j)
    (hl : ∀ j ∈ T, Live A (g j) ∧ (g j).items ⊆ S)
    (hf : ∀ i ∈ S, (∑ j ∈ T, if i ∈ (g j).items then z j else 0) ≤ dynCap A i) :
    ∃ pk : Packing A, (∀ d, 0 < pk.wt d → d.items ⊆ S) ∧
      pk.val = ∑ j ∈ T, price (g j) * z j := by
  let wt (d : Column inst) := ∑ j ∈ T, if g j = d then z j else 0
  have eq (f : Column inst → ℝ) : ∑ d, f d * wt d = ∑ j ∈ T, f (g j) * z j := by
    simp only [wt,mul_sum]
    rw [sum_comm]
    simp [mul_ite]
  have valid (d) (hd : 0 < wt d) : Live A d ∧ d.items ⊆ S := by
    by_contra hh
    exact hd.ne' (sum_eq_zero fun j hj => ite_eq_right (fun he : g j = d => hh (he ▸ hl j hj)))
  have feas (i) : load wt i ≤ dynCap A i := by
    rw [load,eq]
    simp only [inc,ite_mul,one_mul,zero_mul]
    by_cases hi : i ∈ S
    · exact hf i hi
    rw [sum_eq_zero fun j hj => ite_eq_right (fun he => hi ((hl j hj).2 he))]
    exact cap_nn _ _
  have nn : NN wt := fun _ => sum_nonneg fun j hj => by split; exact hn j hj; exact le_rfl
  exact ⟨⟨wt,nn,fun d hd => (valid d hd).1,feas⟩,fun d hd => (valid d hd).2,eq price⟩

/-- Use the same two items a,b at total weight m. Each j in T extends the pair
to a triangle at weight val j. Put the balance on the pair itself. -/
private theorem pack_triangles (r : Residual Z q S) (ha : a ∈ S) (hb : b ∈ S)
    (hv : v ∈ Z.A.V) (tv : Pair v a b) (ht : T ⊆ S)
    (htri : ∀ j ∈ T, j ≠ a ∧ j ≠ b ∧ Family Z.A q {a,b,j})
    {m : ℝ} (hm : mass inst.val T ≤ m) (hma : m ≤ dynCap Z.A a) (hmb : m ≤ dynCap Z.A b) :
    ∃ pk : Packing Z.A, (∀ d, 0 < pk.wt d → d.items ⊆ S) ∧ pk.val = m + mass inst.val T := by
  let g (j : I) : Column inst := if j = a then .inl v else .inr (q,{a,b,j})
  let z (j : I) := if j = a then m - mass inst.val T else inst.val j
  have han : a ∉ T := fun h => (htri _ h).1 rfl
  have hn (j) (_ : j ∈ insert a T) : 0 ≤ z j := by
    unfold z
    split
    · exact sub_nonneg.mpr hm
    exact inst.val_nonneg _
  have hl (j) (hj : j ∈ insert a T) : Live Z.A (g j) ∧ (g j).items ⊆ S := by
    rcases mem_insert.mp hj with rfl|hj
    · simp only [g,ite_true,Live,items]
      exact ⟨⟨hv,tv.card.ge,by rw [tv.card]; decide⟩,tv.subset ha hb⟩
    obtain ⟨hja,hjb,hj'⟩ := htri j hj
    simp only [g,ite_eq_right hja,Live,items]
    exact ⟨⟨hj',by simp [tv.ne,hja.symm,hjb.symm]⟩,
      insert_subset ha (insert_subset hb (singleton_subset_iff.mpr (ht hj)))⟩
  have hf (i) (hi : i ∈ S) :
      (∑ j ∈ insert a T, if i ∈ (g j).items then z j else 0) ≤ dynCap Z.A i := by
    rw [sum_insert han,sum_congr (s₂ := T) (g := fun j =>
      if i ∈ ({a,b,j} : Finset I) then inst.val j else 0) rfl
      (fun j hj => by simp only [g,z,ite_eq_right (htri j hj).1,items])]
    simp only [g,z,ite_true,items,tv.eq,mem_insert,mem_singleton]
    by_cases h : i = a ∨ i = b
    · rcases h with rfl|rfl
      · simpa [mass] using hma
      · simpa [mass] using hmb
    obtain ⟨hia,hib⟩ := not_or.mp h
    simp only [hia,hib,false_or,ite_false,zero_add,sum_ite_eq]
    split
    · exact val_le_dynCap Z hi r
    exact cap_nn _ _
  obtain ⟨pk,hs,he⟩ := pack (insert a T) g z hn hl hf
  refine ⟨pk,hs,?_⟩
  rw [he,sum_insert han,sum_congr (s₂ := T) (g := fun j => 2 * inst.val j) rfl
    (fun j hj => by simp only [g,z,ite_eq_right (htri j hj).1,price]),← mul_sum]
  simp only [g,z,ite_true,price,mass]
  ring

/-- Put the value of the smaller item on the pair. -/
theorem local_packing_pair (r : Residual Z q S) (ha : a ∈ S) (hb : b ∈ S) (hne : a ≠ b)
    (h : 1 ≤ inst.val a + inst.val b) (hle : inst.val b ≤ inst.val a) :
    ∃ pk : Packing Z.A, (∀ d, 0 < pk.wt d → d.items ⊆ {a,b}) ∧ inst.val b ≤ pk.val := by
  obtain ⟨v,hv,_,tv⟩ := r.pair ha hb hne h
  have hs := insert_subset ha (singleton_subset_iff.mpr hb)
  obtain ⟨pk,hp,he⟩ := pack_triangles (r.sub hs) (by simp) (by simp) hv tv
    (empty_subset _) (by simp) (by simpa using inst.val_nonneg b)
    (hle.trans (val_le_dynCap Z ha r)) (val_le_dynCap Z hb r)
  exact ⟨pk,hp,by simp [he]⟩

/-- Split the value of b between the triangle and the pair ab. -/
theorem local_packing_triangle (r : Residual Z q S) (t : Family Z.A q K) (hs : K ⊆ S)
    (he : K = {a,b,c}) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcb : inst.val c ≤ inst.val b) (hba : inst.val b ≤ inst.val a) :
    ∃ pk : Packing Z.A, (∀ d, 0 < pk.wt d → d.items ⊆ K) ∧
      inst.val b + inst.val c ≤ pk.val := by
  subst K
  have ha : a ∈ ({a,b,c} : Finset I) := by simp
  have hb : b ∈ ({a,b,c} : Finset I) := by simp
  obtain ⟨v,hv,_,tv⟩ := t _ ha _ hb hab
  obtain ⟨pk,hp,he⟩ := pack_triangles (r.sub hs) ha hb hv tv (T := {c}) (by simp)
    (by simpa using And.intro hac.symm (And.intro hbc.symm t)) (by simpa using hcb)
    (hba.trans (val_le_dynCap Z (hs ha) r)) (val_le_dynCap Z (hs hb) r)
  exact ⟨pk,hp,by simp [he]⟩

private theorem four_caps (r : Residual Z q S) (hs : K ⊆ S) (hk : K.card = 4)
    (t : Family Z.A q K) :
    ∃ a ∈ K, 1 / 3 < dynCap Z.A a ∧ ∀ i ∈ K, i ≠ a → dynCap Z.A i = 1 := by
  have tri (a i : I) (ha : a ∈ K) (hi : i ∈ K) :
      ∃ T, Tri Z.A q T ∧ a ∈ T ∧ i ∈ T := by
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < ((K.erase a).erase i).card by
      have := pred_card_le_card_erase (a := i) (s := K.erase a)
      rw [card_erase_of_mem ha,hk] at this
      omega)
    obtain ⟨hji,hj⟩ := mem_erase.mp hj
    obtain ⟨hja,hj⟩ := mem_erase.mp hj
    exact ⟨K.erase j,⟨t.sub (erase_subset _ _),by rw [card_erase_of_mem hj,hk]⟩,
      mem_erase.mpr ⟨hja.symm,ha⟩,mem_erase.mpr ⟨hji.symm,hi⟩⟩
  obtain ⟨a,ha,h⟩ : ∃ a ∈ K, ∀ i ∈ K, i ≠ a → dynCap Z.A i = 1 := by
    by_cases hx : ∃ a ∈ K, NonunitItem Z.A a
    · obtain ⟨a,ha,hn⟩ := hx
      refine ⟨a,ha,fun i hi hne => ?_⟩
      obtain ⟨T,ht,ha',hi'⟩ := tri a i ha hi
      exact ((ht.unique_nonunit (terminal_values Z (.refl _)) ha' hn).2.2 i hi' hne).2.2
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < K.card by omega)
    exact ⟨a,ha,fun i hi _ => ite_eq_right (show ¬NonunitItem Z.A i from
      fun hn => hx ⟨i,hi,hn⟩)⟩
  obtain ⟨T,ht,ha',_⟩ := tri a a ha ha
  exact ⟨a,ha,(Terminal.triangle_item ht.1 ht.2 ha').trans_le (val_le_dynCap Z (hs ha) r),h⟩

/-- Index the four triangles by the omitted item. Omit the possible nonunit item
with weight 7/9, and each of the other items with weight 1/9. -/
theorem local_packing_k4 (r : Residual Z q S) (h4 : HasFamily Z.A q S 4) :
    ∃ pk : Packing Z.A, (∀ d, 0 < pk.wt d → d.items ⊆ S) ∧ (20 / 9 : ℝ) ≤ pk.val := by
  obtain ⟨K,hs,hk,t⟩ := h4
  obtain ⟨a,ha,hc,hu⟩ := four_caps r hs hk t
  let g (j : I) : Column inst := .inr (q,K.erase j)
  let z (j : I) : ℝ := if j = a then 7 / 9 else 1 / 9
  have hn (j) (_ : j ∈ K) : 0 ≤ z j := by unfold z; split <;> norm_num
  have hl (j) (hj : j ∈ K) : Live Z.A (g j) ∧ (g j).items ⊆ K :=
    ⟨⟨t.sub (erase_subset _ _),by rw [card_erase_of_mem hj,hk]⟩,erase_subset _ _⟩
  have total : mass z K = 10 / 9 := by
    rw [← mass_erase z ha,mass,sum_congr (g := fun _ => (1 / 9 : ℝ)) rfl
      (fun _ hj => ite_eq_right (mem_erase.mp hj).1),sum_const,card_erase_of_mem ha,hk]
    norm_num [z]
  have hf (i) (hi : i ∈ K) :
      (∑ j ∈ K, if i ∈ (g j).items then z j else 0) ≤ dynCap Z.A i := by
    simp only [g,items,mem_erase,hi,and_true,← sum_filter,filter_ne]
    have he := (mass_erase z hi).trans total
    change mass z (K.erase i) ≤ _
    by_cases h : i = a
    · subst i
      rw [show z a = 7 / 9 by simp [z]] at he
      linarith only [he,hc]
    rw [hu i hi h]
    rw [show z i = 1 / 9 from ite_eq_right h] at he
    linarith only [he]
  obtain ⟨pk,hp,he⟩ := pack K g z hn hl hf
  refine ⟨pk,fun d hd => (hp d hd).trans hs,?_⟩
  simp only [g,price,← mul_sum] at he
  change pk.val = 2 * mass z K at he
  linarith only [he,total]

/-- Complete a prescribed explosion at ac by forcing the surviving pair ab. -/
private theorem triangle_cost (t : Family Z.A q {a,b,c}) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hp : v.player = q) (tv : Pair v a c) (e : Z.A.Adj v w)
    (hw : c ∈ w.items) (hc : 3 ≤ w.items.card) :
    11 / 6 < inst.val a + inst.val b := by
  obtain ⟨B,k⟩ := Z.blast e
  have t' := Z.discard (fHalf p inst).rates (.refl _) t hp (by simp) (by simp) tv k.shot hw
  obtain ⟨u,hu,_,tu⟩ := t' a (by simp [hac]) b (by simp [hbc]) hab
  obtain ⟨C,z,ez⟩ := force hu
  have h2 := Terminal.two (k.batch.trans ez.batch)
  have h1 := (valNN inst).shared (mem_union_left w.items tv.left)
    (mem_union_left z.items tu.left)
  obtain ⟨i,hi,hz⟩ := ez.adj.meet
  have h3 := union_add hi hz
  rw [tu.sum] at h3
  rw [tv.union hw] at h1 h2
  have h4 := cap_lt e.right hc
  rw [cap_mass e.right hc] at h4
  linarith only [h1,h2,h3,h4,(valNN inst).insert a w.items]

private theorem unit_of_high (h : 5 / 6 < inst.val i) : dynCap Z.A i = 1 := by
  apply ite_eq_right
  rintro ⟨v,hv,hc,hi⟩
  have hc' : (3 : ℝ) ≤ v.items.card := by exact_mod_cast hc
  linarith only [h,Terminal.upper hv hc hi,hc']

private theorem many_triangles (r : Residual Z q S) (t : TopThree inst S a b c)
    (h4 : ¬HasFamily Z.A q S 4) (hm : mass inst.val ((partners inst S a).erase b) < 1)
    (hn : (partners inst S a).erase b ≠ {c}) :
    ∃ pk : Packing Z.A, (∀ d, 0 < pk.wt d → d.items ⊆ S) ∧
      pk.val = 1 + mass inst.val ((partners inst S a).erase b) := by
  let E := (partners inst S a).erase b
  have hs : E ⊆ S := fun _ hj => (partner.mp (mem_erase.mp hj).2).2.1
  have tri := t.tri r
  obtain ⟨v,hv,hp,tv⟩ := tri a (by simp) c (by simp) t.ca.symm
  obtain ⟨w,e,hw,_⟩ := Z.through (fHalf p inst).rates hv tv
  have hh : E ⊆ w.items := by
    intro j hj
    by_cases h : j = c
    · exact h.symm ▸ hw
    obtain ⟨hne,hj',hj''⟩ := partner.mp (mem_erase.mp hj).2
    obtain ⟨u,hu,hq,tu⟩ := r.pair t.first.mem hj' hne.symm hj''
    exact (fHalf p inst).pair_forced e tv hw hu (hq.trans hp.symm) tu (t.small r h4 hj h)
  have hc : 3 ≤ w.items.card := by
    have hlt := card_lt_card (show E ⊂ w.items from
      ⟨hh,fun h => hm.not_ge (w.one.trans ((valNN inst).mono h))⟩)
    have htwo : 1 < E.card := by
      by_contra! h
      exact hn (eq_of_subset_of_card_le (singleton_subset_iff.mpr t.third.mem)
        (by rw [card_singleton]; exact h)).symm
    omega
  have high := triangle_cost tri t.ba.symm t.ca.symm t.cb.symm hp tv e hw hc
  have hb := (partner.mp t.hb).2.1
  have ha' : 5 / 6 < inst.val a := by linarith only [high,r.thin b hb]
  have hb' : 5 / 6 < inst.val b := by linarith only [high,r.thin a t.first.mem]
  obtain ⟨u,hu,_,tu⟩ := tri a (by simp) b (by simp) t.ba.symm
  refine pack_triangles r t.first.mem hb hu tu hs ?_ hm.le
    (unit_of_high ha').ge (unit_of_high hb').ge
  intro j hj
  obtain ⟨hjb,hj'⟩ := mem_erase.mp hj
  have hbj : 1 ≤ inst.val b + inst.val j := by
    linarith only [hb',Terminal.item e.right (hh hj)]
  exact ⟨(partner.mp hj').1,hjb,(triangle r t.first.mem t.hb hj' hjb.symm hbj).2.2⟩

private theorem with_triangle (r : Residual Z q S) (t : TopThree inst S a b c)
    (h4 : ¬HasFamily Z.A q S 4) :
    ∃ pk : Packing Z.A, (∀ d, 0 < pk.wt d → d.items ⊆ S) ∧ mass inst.val S - 1 ≤ pk.val := by
  obtain ⟨h1,h2⟩ := (fHalf p inst).triangle_parts r t h4
  have hs : partners inst S a ⊆ S := fun _ hj => (partner.mp hj).2.1
  have h : mass inst.val S - 1 < inst.val b + mass inst.val ((partners inst S a).erase b) := by
    linarith only [h1,mass_diff inst.val hs,mass_erase inst.val t.hb]
  by_cases he : (partners inst S a).erase b = {c}
  · rw [he,mass_single] at h
    obtain ⟨hk,_,ht⟩ := triangle r t.first.mem t.hb t.hc t.cb.symm t.pair
    obtain ⟨pk,hp,hv⟩ := local_packing_triangle r ht hk rfl t.ba.symm t.ca.symm t.cb.symm
      (t.second.le _ t.hc) (t.first.le _ (hs t.hb))
    exact ⟨pk,fun d hd => (hp d hd).trans hk,h.le.trans hv⟩
  obtain ⟨pk,hp,hv⟩ := many_triangles r t h4 h2 he
  exact ⟨pk,hp,by linarith only [h,hv,r.thin _ (hs t.hb)]⟩

/-! Greedy packing in the absence of a triangle. -/

/-- Fill in decreasing order. Every upper set D, including one ending at a tie,
receives the smaller of the target and the available value in D. -/
private theorem greedy (inst : Instance P I) (T : Finset I) {m : ℝ} (hm : 0 ≤ m) :
    ∃ z : I → ℝ, NN z ∧ (∀ i, z i ≤ inst.val i) ∧
      ∀ D ⊆ T, (∀ i ∈ D, ∀ j ∈ T, inst.val i ≤ inst.val j → j ∈ D) →
        mass z D = min m (mass inst.val D) := by
  induction T using Finset.induction_on_max_value inst.val generalizing m with
  | empty =>
    refine ⟨fun _ => 0,fun _ => le_rfl,inst.val_nonneg,fun D hd _ => ?_⟩
    rw [subset_empty.mp hd,mass_empty,mass_empty,min_eq_right hm]
  | insert a T ha top ih =>
    let b := min m (inst.val a)
    obtain ⟨z,hn,hv,hz⟩ := ih (sub_nonneg.mpr (show b ≤ m from min_le_left _ _))
    let z' (i : I) := if i = a then b else z i
    refine ⟨z',?_,?_,fun D hd hup => ?_⟩
    · intro i
      unfold z'
      split
      · exact le_min hm (inst.val_nonneg _)
      exact hn i
    · intro i
      unfold z'
      split
      · next h => rw [h]; exact min_le_right _ _
      exact hv i
    rcases D.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · rw [mass_empty,mass_empty,min_eq_right hm]
    have had : a ∈ D := by
      rcases mem_insert.mp (hd hi) with he|hi'
      · exact he ▸ hi
      exact hup i hi a (mem_insert_self _ _) (top i hi')
    have hs : D.erase a ⊆ T := by
      rw [← erase_insert ha]
      exact erase_subset_erase a hd
    have he := hz (D.erase a) hs (by
      intro i hi j hj hle
      exact mem_erase.mpr ⟨fun h => ha (h ▸ hj),
        hup i (mem_erase.mp hi).2 j (mem_insert_of_mem hj) hle⟩)
    have he' : mass z' (D.erase a) = mass z (D.erase a) :=
      sum_congr rfl fun _ hj => ite_eq_right (mem_erase.mp hj).1
    rw [← mass_erase z' had,he',he,show z' a = b by simp [z'],← mass_erase inst.val had]
    rcases le_total m (inst.val a) with h|h
    · have hl := (valNN inst).nonneg (D.erase a)
      rw [show b = m from min_eq_left h,sub_self,min_eq_left hl,zero_add,
        min_eq_left (by linarith only [hl,h])]
    rw [show b = inst.val a from min_eq_right h,← min_add_add_right,sub_add_cancel]

/-- Every minimal bundle inside S uses exactly one item of T. -/
private structure HitsOnce (inst : Instance P I) (S T : Finset I) : Prop where
  meet : ∀ {v : Bundle inst 1}, v.items ⊆ S → ∃ i ∈ v.items, i ∈ T
  single : ∀ {v : Bundle inst 1}, v.items ⊆ S → (v.items ∩ T).card ≤ 1

private theorem HitsOnce.eq (h : HitsOnce inst S T) (hs : v.items ⊆ S)
    (hi : i ∈ v.items) (hi' : i ∈ T) (hj : j ∈ v.items) (hj' : j ∈ T) : i = j :=
  card_le_one_iff.mp (h.single hs) (mem_inter.mpr ⟨hi,hi'⟩) (mem_inter.mpr ⟨hj,hj'⟩)

/-- Removing a set meeting every bundle leaves less than one unit of value. -/
private theorem hitting_bound (r : Residual Z q S)
    (h : ∀ {v : Bundle inst 1}, v.items ⊆ S → ∃ i ∈ v.items, i ∈ T) :
    mass inst.val S - 1 < mass inst.val T := by
  have hlt : mass inst.val (S \ T) < 1 := by
    by_contra! hn
    obtain ⟨v,_,_,hs⟩ := inside r sdiff_subset hn
    obtain ⟨i,hi,ht⟩ := h (hs.trans sdiff_subset)
    exact (mem_sdiff.mp (hs hi)).2 ht
  linarith only [hlt,mass_split inst.val S T,
    (valNN inst).mono (inter_subset_right (s₁ := S) (s₂ := T))]

/-- For each item outside T, the indices of bundles omitting it form an upper
set. Thus all greedy loads are bounded by the original item values. -/
private theorem pack_nested (r : Residual Z q S) (hm : 1 ≤ mass inst.val S)
    (hit : HitsOnce inst S T)
    (active : ∀ t ∈ T, ∃ v ∈ Z.A.V, v.items ⊆ S ∧ t ∈ v.items)
    (nested : ∀ i ∈ S, i ∉ T → ∀ s ∈ T, ∀ t ∈ T, inst.val s ≤ inst.val t →
      ∀ v w : Bundle inst 1, v.items ⊆ S → s ∈ v.items → i ∉ v.items →
        w.items ⊆ S → t ∈ w.items → i ∉ w.items) :
    ∃ pk : Packing Z.A, (∀ d, 0 < pk.wt d → d.items ⊆ S) ∧ mass inst.val S - 1 ≤ pk.val := by
  classical
  let m := mass inst.val S - 1
  obtain ⟨z,hn,hz,hfill⟩ := greedy inst T (sub_nonneg.mpr hm)
  have total : mass z T = m :=
    (hfill T Subset.rfl (fun _ _ _ hj _ => hj)).trans
      (min_eq_left (hitting_bound r hit.meet).le)
  obtain ⟨u,_⟩ := inside r Subset.rfl hm
  let _ : Nonempty (Bundle inst 1) := ⟨u⟩
  choose! g hg using active
  have hl (t) (ht : t ∈ T) : Live Z.A (.inl (g t)) ∧ (g t).items ⊆ S := by
    obtain ⟨hv,hs,_⟩ := hg t ht
    exact ⟨⟨hv,(r.thin.sub hs).card,Terminal.size hv⟩,hs⟩
  have hf (i) (hi : i ∈ S) :
      (∑ t ∈ T, if i ∈ (g t).items then z t else 0) ≤ dynCap Z.A i := by
    apply le_trans _ (val_le_dynCap Z hi r)
    by_cases h : i ∈ T
    · rw [sum_eq_single_of_mem i h,ite_eq_left (hg i h).2.2]
      · exact hz i
      intro t ht hne
      obtain ⟨_,hs,ht'⟩ := hg t ht
      exact ite_eq_right fun hi' => hne (hit.eq hs ht' ht hi' h)
    -- The indices omitting i receive weight first. Together with i they meet every bundle.
    let D := T.filter fun t => i ∉ (g t).items
    have hD : mass z D = min m (mass inst.val D) := by
      apply hfill D (filter_subset _ _)
      intro s hs t ht hle
      obtain ⟨hs,hi'⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨ht,nested i hi h s hs t ht hle (g s) (g t)
        (hg s hs).2.1 (hg s hs).2.2 hi' (hg t ht).2.1 (hg t ht).2.2⟩
    have hiD : m < mass inst.val (insert i D) := by
      apply hitting_bound r
      intro v hs
      by_cases hv : i ∈ v.items
      · exact ⟨i,hv,mem_insert_self _ _⟩
      obtain ⟨t,ht,ht'⟩ := hit.meet hs
      exact ⟨t,ht,mem_insert_of_mem (mem_filter.mpr ⟨ht',
        nested i hi h t ht' t ht' le_rfl v (g t) hs ht hv (hg t ht').2.1 (hg t ht').2.2⟩)⟩
    have he : (∑ t ∈ T, if i ∈ (g t).items then z t else 0) + mass z D = m := by
      rw [← sum_filter]
      exact (sum_filter_add_sum_filter_not T (fun t => i ∈ (g t).items) z).trans total
    have hb := hiD.trans_le ((valNN inst).insert i D)
    rcases le_total m (mass inst.val D) with hle|hle
    · rw [min_eq_left hle] at hD
      linarith only [he,hD,inst.val_nonneg i]
    rw [min_eq_right hle] at hD
    linarith only [he,hD,hb]
  obtain ⟨pk,hp,he⟩ := pack T (fun t => .inl (g t)) z (fun t _ => hn t) hl hf
  simp only [price,one_mul] at he
  exact ⟨pk,hp,(he.trans total).ge⟩

private theorem pair_of_partner (hs : v.items ⊆ S) (hm : mass inst.val (S.erase a) < 1)
    (hi : i ∈ v.items) (hp : i ∈ partners inst S a) : Pair v a i := by
  obtain ⟨hn,_,h⟩ := partner.mp hp
  exact ⟨hn.symm,v.eq_of_ge (insert_subset (mandatory hs hm) (singleton_subset_iff.mpr hi))
    (by rwa [mass_pair _ hn.symm])⟩

private theorem large_sub (hs : v.items ⊆ S) (hm : mass inst.val (S.erase a) < 1)
    (hc : 3 ≤ v.items.card) : v.items ⊆ S \ partners inst S a := by
  intro i hi
  refine mem_sdiff.mpr ⟨hs hi,fun hp => ?_⟩
  have := (pair_of_partner hs hm hi hp).card
  omega

private theorem pairs_only (r : Residual Z q S) (ha : Largest inst S a)
    (hm : 1 ≤ mass inst.val S) (he : mass inst.val (S.erase a) < 1)
    (h1 : mass inst.val (S \ partners inst S a) < 1) :
    ∃ pk : Packing Z.A, (∀ d, 0 < pk.wt d → d.items ⊆ S) ∧ mass inst.val S - 1 ≤ pk.val := by
  have hit : HitsOnce inst S (partners inst S a) := by
    constructor
    · intro v hs
      by_contra! hn
      exact h1.not_ge (v.one.trans ((valNN inst).mono (show v.items ⊆ S \ partners inst S a
        from fun i hi => mem_sdiff.mpr ⟨hs hi,hn i hi⟩)))
    intro v hs
    apply card_le_one_iff.mpr
    intro i j hi hj
    obtain ⟨hi,hi'⟩ := mem_inter.mp hi
    obtain ⟨hj,hj'⟩ := mem_inter.mp hj
    exact (((pair_of_partner hs he hi hi').mem.mp hj).resolve_left (partner.mp hj').1).symm
  refine pack_nested r hm hit ?_ ?_
  · intro t ht
    obtain ⟨hn,ht,h⟩ := partner.mp ht
    obtain ⟨v,hv,_,tv⟩ := r.pair ha.mem ht hn.symm h
    exact ⟨v,hv,tv.subset ha.mem ht,tv.right⟩
  intro i _ hi _ _ t ht _ v w hv _ hn hw ht' hi'
  rcases (pair_of_partner hw he ht' ht).mem.mp hi' with rfl|rfl
  · exact hn (mandatory hv he)
  exact hi ht

/-- In the base with all partners removed, the prefix except its last item is
mandatory. In particular it supplies two common items of all larger bundles. -/
private theorem common_items (r : Residual Z q S) (ha : Largest inst S a)
    (h1 : 1 ≤ mass inst.val (S \ partners inst S a)) :
    ∃ D : Finset I, 2 ≤ D.card ∧
      ∀ v : Bundle inst 1, v.items ⊆ S \ partners inst S a → D ⊆ v.items := by
  obtain ⟨v,hv,hp,_,hc,i,_,_,t⟩ := r.base ha h1
  have h := fHalf p inst
  obtain ⟨w,e,hw⟩ := h.through hv t.last
  have ho := h.outside (r.sub sdiff_subset) e hp t hw hc
  refine ⟨v.items.erase i,by rw [card_erase_of_mem t.last]; omega,?_⟩
  intro u hs b hb
  obtain ⟨hn,hb⟩ := mem_erase.mp hb
  have hbw : b ∉ w.items := fun hb' => hn (h.unique e hb hb' t.last hw)
  apply mandatory hs
  refine outside_erase h (r.sub sdiff_subset) e hp (t.sub hb) hbw ho ?_
  intro j hj
  obtain ⟨hj,hj'⟩ := mem_inter.mp hj
  apply le_trans _ (t.least _ hb)
  by_cases hvj : j ∈ v.items
  · rw [h.unique e hvj hj' t.last hw]
  exact t.later _ hj hvj

/-- A smallest active item other than a is cheaper than every partner. -/
private theorem smallest_active (r : Residual Z q S) (ha : Largest inst S a)
    (he : mass inst.val (S.erase a) < 1) (h1 : 1 ≤ mass inst.val (S \ partners inst S a)) :
    ∃ u ∈ Z.A.V, u.player = q ∧ u.items ⊆ S ∧ 3 ≤ u.items.card ∧
      ∃ y ∈ u.items.erase a, ∀ v : Bundle inst 1, v.items ⊆ S →
        ∀ j ∈ v.items, j ≠ a → inst.val y ≤ inst.val j := by
  classical
  let L := (S.erase a).filter fun j => ∃ v : Bundle inst 1, v.items ⊆ S ∧ j ∈ v.items
  obtain ⟨v,_,_,_,_,i,hi,hlo,t⟩ := r.base ha h1
  have hs := t.sub.trans sdiff_subset
  have hiL : i ∈ L := mem_filter.mpr ⟨mem_erase.mpr ⟨hi,hs t.last⟩,v,hs,t.last⟩
  obtain ⟨y,hy,hmin⟩ := exists_min_image L inst.val ⟨i,hiL⟩
  obtain ⟨hy,v,hv,hyv⟩ := mem_filter.mp hy
  obtain ⟨hne,hy⟩ := mem_erase.mp hy
  obtain ⟨u,hu,hp,hu'⟩ := r.copy hv
  have hus : u.items ⊆ S := hu'.le.trans hv
  have hyu : y ∈ u.items := by rwa [hu']
  refine ⟨u,hu,hp,hus,?_,y,mem_erase.mpr ⟨hne,hyu⟩,?_⟩
  · have hc := (r.thin.sub hus).card
    by_contra! hn
    obtain ⟨b,tb⟩ := pair_of_two (by omega) (mandatory hus he)
    have hb := (tb.mem.mp hyu).resolve_left hne
    rw [← hb] at tb
    linarith only [tb.ge,hmin i hiL,hlo]
  intro w hw j hj hj'
  exact hmin j (mem_filter.mpr ⟨mem_erase.mpr ⟨hj',hw hj⟩,w,hw,hj⟩)

/-- A neighbor through any j other than a in a larger bundle meets every
bundle in S. A disjoint larger bundle would survive with two paid items. -/
private theorem through_large (r : Residual Z q S) (ha : Largest inst S a)
    (he : mass inst.val (S.erase a) < 1) (h1 : 1 ≤ mass inst.val (S \ partners inst S a))
    (hu : u ∈ Z.A.V) (hp : u.player = q) (hs : u.items ⊆ S) (hc : 3 ≤ u.items.card)
    (hj : j ∈ u.items) (hne : j ≠ a) :
    ∃ W : Finset I, j ∈ W ∧ HitsOnce inst S W := by
  have h := fHalf p inst
  obtain ⟨w,e,hw⟩ := h.through hu hj
  have hua := mandatory hs he
  have hn : a ∉ w.items := fun ha' => hne (h.unique e hj hw hua ha')
  have hbase := large_sub hs he hc
  have hcov := cover_partners h r ha e hp hua hn hj (base_small (hbase hj) hne)
  obtain ⟨D,hd,hD⟩ := common_items r ha h1
  refine ⟨w.items,hw,?_,?_⟩
  · intro v hv
    have hvc := (r.thin.sub hv).card
    by_cases h3 : 3 ≤ v.items.card
    · by_contra! hh
      obtain ⟨B,k⟩ := Z.blast e
      obtain ⟨z,hz,hq,heq⟩ := r.copy hv
      have hb := k.shot.keep hz (hq.trans hp.symm) (by rw [heq]; exact hh)
      have hsub : D ⊆ z.items ∩ (u.items ∪ w.items) := by
        rw [heq]
        exact subset_inter (hD v (large_sub hv he h3)) ((hD u hbase).trans subset_union_left)
      have := (card_le_card hsub).trans (h.survives k.shot hb)
      omega
    obtain ⟨b,tb⟩ := pair_of_two (by omega) (mandatory hv he)
    exact ⟨b,tb.right,hcov (partner.mpr ⟨tb.ne.symm,hv tb.right,tb.ge⟩)⟩
  intro v hv
  obtain ⟨z,hz,hq,heq⟩ := r.copy hv
  rw [← heq]
  exact h.same_player e hz (hq.trans hp.symm)

/-- Replacing the unique hit by a heavier outside item still reaches one.
A minimal subset must therefore hit the same set at the replacement item. -/
private theorem HitsOnce.replace (hit : HitsOnce inst S T) (r : Residual Z q S)
    (hs : v.items ⊆ S) (hi : i ∈ v.items) (hi' : i ∈ T) (hj : j ∈ S)
    (hn : j ∉ v.items) (hle : inst.val i ≤ inst.val j) : j ∈ T := by
  have sub := insert_subset hj ((erase_subset i v.items).trans hs)
  have hm : 1 ≤ mass inst.val (insert j (v.items.erase i)) := by
    have hne : j ∉ v.items.erase i := fun h => hn (mem_erase.mp h).2
    rw [mass,sum_insert hne]
    change 1 ≤ inst.val j + mass inst.val (v.items.erase i)
    linarith only [v.one,mass_erase inst.val hi,hle]
  obtain ⟨w,_,_,hw⟩ := inside r sub hm
  obtain ⟨x,hx,hx'⟩ := hit.meet (hw.trans sub)
  rcases mem_insert.mp (hw hx) with rfl|h
  · exact hx'
  exact ((mem_erase.mp h).1 (hit.eq hs (mem_erase.mp h).2 hx' hi hi')).elim

/-- Use the active items of the neighbor through the smallest active item y
as indices. The remaining items of every bundle belong to u minus y. -/
private theorem larger_bundles (r : Residual Z q S) (ha : Largest inst S a)
    (hm : 1 ≤ mass inst.val S) (he : mass inst.val (S.erase a) < 1)
    (h1 : 1 ≤ mass inst.val (S \ partners inst S a)) :
    ∃ pk : Packing Z.A, (∀ d, 0 < pk.wt d → d.items ⊆ S) ∧ mass inst.val S - 1 ≤ pk.val := by
  classical
  obtain ⟨u,hu,hp,hs,hc,y,hy,hmin⟩ := smallest_active r ha he h1
  obtain ⟨hne,hy⟩ := mem_erase.mp hy
  have through := fun {j} hj hn => through_large r ha he h1 hu hp hs hc (j := j) hj hn
  obtain ⟨W,hyw,hw⟩ := through hy hne
  let T := W.filter fun t => ∃ v ∈ Z.A.V, v.items ⊆ S ∧ t ∈ v.items
  have active {v : Bundle inst 1} (hv : v.items ⊆ S) {i} (hi : i ∈ v.items) (hi' : i ∈ W) :
      i ∈ T := by
    obtain ⟨z,hz,_,hz'⟩ := r.copy hv
    exact mem_filter.mpr ⟨hi',z,hz,hz'.le.trans hv,by rwa [hz']⟩
  have hit : HitsOnce inst S T := by
    constructor
    · intro v hv
      obtain ⟨i,hi,hi'⟩ := hw.meet hv
      exact ⟨i,hi,active hv hi hi'⟩
    intro v hv
    exact (card_le_card (inter_subset_inter Subset.rfl (filter_subset _ _))).trans (hw.single hv)
  have outside {v : Bundle inst 1} (hv : v.items ⊆ S) {i} (hi : i ∈ v.items) (hn : i ∉ T) :
      i ∈ u.items := by
    by_contra hn'
    have hia : i ≠ a := fun h => hn' (h.symm ▸ mandatory hs he)
    exact hn (active hv hi (hw.replace r hs hy hyw (hv hi) hn' (hmin v hv i hi hia)))
  refine pack_nested r hm hit (fun t ht => (mem_filter.mp ht).2) ?_
  intro i _ hi s hst t htt hle v w hv hsv hiv hws htw hiw
  have hia : i ≠ a := fun h => hiv (h.symm ▸ mandatory hv he)
  have hiu := outside hws hiw hi
  obtain ⟨D,hiD,hD⟩ := through hiu hia
  -- The hit of v on D is outside u, as v omits i. It must be s.
  obtain ⟨k,hk,hkD⟩ := hD.meet hv
  have hkT : k ∈ T := by
    by_contra hn
    exact hiv ((hD.eq hs (outside hv hk hn) hkD hiu hiD) ▸ hk)
  have hsD : s ∈ D := (hit.eq hv hk hkT hsv hst) ▸ hkD
  have htD : t ∈ D := by
    by_cases htv : t ∈ v.items
    · exact (hit.eq hv hsv hst htv htt) ▸ hsD
    exact hD.replace r hv hsv hsD (hws htw) htv hle
  exact hi ((hD.eq hws htw htD hiw hiD) ▸ htt)

private theorem zero_local (A : State inst) (hm : mass inst.val S ≤ 1) :
    ∃ pk : Packing A, (∀ d, 0 < pk.wt d → d.items ⊆ S) ∧ mass inst.val S - 1 ≤ pk.val := by
  let pk : Packing A := ⟨0,fun _ => le_rfl,fun _ hd => (lt_irrefl (0 : ℝ) hd).elim,
    fun i => by simpa [load] using cap_nn A i⟩
  refine ⟨pk,fun _ hd => (lt_irrefl (0 : ℝ) hd).elim,?_⟩
  simpa [pk,Packing.val,objective] using sub_nonpos.mpr hm

/-- Local Packing Lemma. In the absence of a complete four-set, a packing
supported inside the residual set earns its value minus one. -/
theorem local_packing_no_k4 (r : Residual Z q S) (h4 : ¬HasFamily Z.A q S 4) :
    ∃ pk : Packing Z.A, (∀ d, 0 < pk.wt d → d.items ⊆ S) ∧ mass inst.val S - 1 ≤ pk.val := by
  rcases le_or_gt (mass inst.val S) 1 with h|h
  · exact zero_local Z.A h
  have hs : S.Nonempty := by
    by_contra! hn
    norm_num [hn] at h
  obtain ⟨a,ha⟩ := largest inst hs
  by_cases ht : HasFamily Z.A q S 3
  · obtain ⟨b,c,t⟩ := top_three ha ht
    exact with_triangle r t h4
  have he := Half.triangle_free_erase (fHalf p inst) r ht ha
  by_cases h1 : 1 ≤ mass inst.val (S \ partners inst S a)
  · exact larger_bundles r ha h.le he h1
  exact pairs_only r ha h.le he (lt_of_not_ge h1)

end SantaClausGap
