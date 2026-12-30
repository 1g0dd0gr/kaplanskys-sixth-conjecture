/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
module

public import LeanK6.ColoredSpheres.TensorActions.Action
public import LeanK6.ColoredSpheres.TensorActions.Diagonal
public import LeanK6.ColoredSpheres.Cabling.Clutch

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4000

/-! §§3.3, 4.1. The motions of the strands by elements of the tensor
powers. The word whose labels are the regular representation carries the
action of all braids, and the ordered braids act by left multiplication.
With the turns of the frames this is a homomorphism from the twisted
motions, and it sends the geometric twist about consecutive strands to
the diagonal element of the twist on these strands. -/
noncomputable section
open TensorProduct Coalgebra HopfAlgebra

namespace LeanK6.ColoredSpheres.Braid.DiskBraids
variable {m : ℕ}

/-- The full twists about consecutive marks generate the ordered braids. -/
theorem ordered_le_twists :
    ordered m ≤ Subgroup.closure {g | ∃ l t, l+t ≤ m ∧ g = twist m l t} := by
  let M := Subgroup.closure {g | ∃ l t, l+t ≤ m ∧ g = twist m l t}
  have around {l t : ℕ} (h : l+t+1 ≤ m) : under m l t*over m l t ∈ M := by
    rw [Cable.around_split]
    exact M.mul_mem (Subgroup.subset_closure ⟨l,t+1,by omega,rfl⟩)
      (M.inv_mem (Subgroup.subset_closure ⟨l+1,t,by omega,rfl⟩))
  refine (Chords.ordinary_generation (m := m)).ge.trans ((Subgroup.closure_le _).mpr ?_)
  rintro _ ⟨i,t,h,rfl⟩
  rw [Cable.chord_split h]
  exact M.mul_mem (M.inv_mem (around (by omega))) (around (by omega))
end LeanK6.ColoredSpheres.Braid.DiskBraids

namespace LeanK6.PeriodMaps.Tensor
open LeanK6.ColoredSpheres LeanK6.ColoredSpheres.Braid LeanK6.ColoredSpheres.Braid.RibbonOperators
open LeanK6.PeriodMaps.Sphere.Geo.Latitude
open LeanK6.ColoredSpheres.Braid.DiskBraids LeanK6.ColoredSpheres.Braid.DiskBraids.Cable
universe u
variable {k : Type u} [Field k] {D : Type u} [Ring D] [HopfAlgebra k D] [Module.Finite k D]

section Frames
variable (c : Dˣ) (hc : ∀ d : D, Commute (c : D) d)

variable (k) in
/-- Powers of a unit on the strands. -/
def frames : ∀ m, Torus.Wind (Fin m) → Pow k D m
  | 0, _ => 1
  | m+1, w => cons ((c^(Multiplicative.toAdd (w 0)) : Dˣ) : D) (frames m fun i => w i.succ)

theorem frames_one (m : ℕ) : (frames k c m 1 : Pow k D m) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change cons ((c^(0:ℤ) : Dˣ) : D) (frames k c m 1) = 1
    rw [zpow_zero,ih]
    rfl

theorem frames_mul {m : ℕ} (v w : Torus.Wind (Fin m)) :
    (frames k c m (v*w) : Pow k D m) = frames k c m v*frames k c m w := by
  induction m with
  | zero => exact (one_mul 1).symm
  | succ m ih =>
    change cons ((c^(Multiplicative.toAdd (v 0)+Multiplicative.toAdd (w 0)) : Dˣ) : D)
      (frames k c m ((fun i => v i.succ)*fun i => w i.succ)) = cons _ _*cons _ _
    rw [cons_mul,ih,zpow_add,Units.val_mul]

theorem frames_pow {m r : ℕ} (hr : c^r = 1) (w : Torus.Wind (Fin m)) :
    (frames k c m w : Pow k D m)^r = 1 := by
  have e (n : ℕ) : (frames k c m w : Pow k D m)^n = frames k c m (w^n) := by
    induction n with
    | zero => rw [pow_zero,pow_zero,frames_one]
    | succ n ih => rw [pow_succ,pow_succ,ih,frames_mul]
  rw [e]
  clear e
  induction m with
  | zero => rfl
  | succ m ih =>
    change cons ((c^(Multiplicative.toAdd ((w 0)^r)) : Dˣ) : D) (frames k c m ((fun i => w i.succ)^r)) = 1
    rw [ih,toAdd_pow,nsmul_eq_mul,zpow_mul,zpow_natCast,hr,one_zpow]
    rfl

include hc in
theorem frames_central {m : ℕ} (w : Torus.Wind (Fin m)) (x : Pow k D m) :
    Commute (frames k c m w) x := by
  induction m with
  | zero => exact Commute.one_left x
  | succ m ih =>
    induction x using cons_induction with
    | add x y hx hy => exact hx.add_right hy
    | tmul d b =>
      have h : Commute ((c^(Multiplicative.toAdd (w 0)) : Dˣ) : D) d :=
        (Commute.units_zpow_left (hc d) _)
      change cons _ _*cons _ _ = cons _ _*cons _ _
      rw [cons_mul,cons_mul,h.eq,(ih _ b).eq]

/-- The turns of the frames of the first strands. -/
theorem curls_span (t m : ℕ) : (curls (c : D) t m : Pow k D m)*frames k c m (span m 0 t) = 1 := by
  induction m generalizing t with
  | zero =>
    cases t with
    | zero => exact one_mul 1
    | succ t => exact one_mul 1
  | succ m ih =>
    cases t with
    | zero =>
      have e : span (m+1) 0 0 = 1 := by
        funext i
        exact ite_eq_right (by omega)
      rw [e,frames_one]
      exact one_mul 1
    | succ t =>
      have e₀ : span (m+1) 0 (t+1) 0 = Multiplicative.ofAdd (-1) :=
        ite_eq_left ⟨Nat.zero_le _,Nat.succ_pos t⟩
      have e₁ : (fun i : Fin m => span (m+1) 0 (t+1) i.succ) = span m 0 t := by
        funext i
        unfold span
        congr 1
        rw [Fin.val_succ]
        exact propext ⟨fun h => ⟨Nat.zero_le _,Nat.lt_of_succ_lt_succ h.2⟩,
          fun h => ⟨Nat.zero_le _,Nat.succ_lt_succ h.2⟩⟩
      change cons (c : D) (curls (c : D) t m)*cons ((c^(Multiplicative.toAdd (span (m+1) 0 (t+1) 0)) :
        Dˣ) : D) (frames k c m (fun i : Fin m => span (m+1) 0 (t+1) i.succ)) = 1
      rw [e₀,e₁,cons_mul,ih,toAdd_ofAdd,zpow_neg_one,Units.mul_inv]
      rfl

theorem frames_span (a b m : ℕ) : (frames k c (m+1) (span (m+1) (a+1) (b+1)) : Pow k D (m+1)) =
    cons 1 (frames k c m (span m a b)) := by
  have e₀ : span (m+1) (a+1) (b+1) 0 = 1 := ite_eq_right (by simp)
  have e₁ : (fun i : Fin m => span (m+1) (a+1) (b+1) i.succ) = span m a b := by
    funext i
    unfold span
    congr 1
    rw [Fin.val_succ]
    exact propext ⟨fun h => ⟨Nat.le_of_succ_le_succ h.1,Nat.lt_of_succ_lt_succ h.2⟩,
      fun h => ⟨Nat.succ_le_succ h.1,Nat.succ_lt_succ h.2⟩⟩
  change cons ((c^(Multiplicative.toAdd (span (m+1) (a+1) (b+1) 0)) : Dˣ) : D)
    (frames k c m (fun i : Fin m => span (m+1) (a+1) (b+1) i.succ)) = _
  rw [e₀,e₁,toAdd_one,zpow_zero,Units.val_one]
end Frames

section Regular
variable (k D) in
/-- The regular representation as a label. -/
def letters : Unit → Label k D := fun _ => ⟨D,Algebra.lmul k D⟩

abbrev row (m : ℕ) : List Unit := List.replicate m ()

/-- The space of the regular word is the tensor power. -/
def unroll : ∀ m, (wordOf (letters k D) (row m)).X ≃ₗ[k] Pow k D m
  | 0 => LinearEquiv.refl k k
  | m+1 => TensorProduct.congr (LinearEquiv.refl k D) (unroll m)

theorem unroll_act {m : ℕ} (h : (row m).length = m) (b : Pow k D m)
    (x : (wordOf (letters k D) (row m)).X) :
    unroll m (act (letters k D) (row m) h b x) = b*unroll m x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change D ⊗[k] (wordOf (letters k D) (row m)).X at x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,mul_add]
    | tmul a x =>
      induction b using cons_induction with
      | add b c hb hc => rw [map_add,LinearMap.add_apply,map_add,hb,hc,add_mul]
      | tmul d b =>
        have h' : (row m).length = m := Nat.succ.inj h
        have e := act_cons (letters k D) () (row m) h' h d b a x
        refine (congrArg (unroll (m+1)) e).trans ?_
        change cons (d*a) (unroll m (act (letters k D) (row m) h' b x)) = cons d b*cons a (unroll m x)
        rw [ih,cons_mul]

theorem shuffle_row {m : ℕ} (g : Disk m) : shuffle m g (row m) = row m :=
  List.perm_replicate.mp (shuffle_perm g (row m))

variable (T : Crossing k D)

/-- The action of a braid on the regular word. -/
def braidRow {m : ℕ} (g : Disk m) :
    (wordOf (letters k D) (row m)).X ≃ₗ[k] (wordOf (letters k D) (row m)).X :=
  (track_exists (letters k D) T g (p := row m) (q := row m) List.length_replicate
    (shuffle_row g)).choose

theorem braidRow_tracks {m : ℕ} (g : Disk m) : Tracks (letters k D) T g (braidRow T g) :=
  (track_exists (letters k D) T g (p := row m) (q := row m) List.length_replicate
    (shuffle_row g)).choose_spec.1

theorem braidRow_mul {m : ℕ} (g h : Disk m) : braidRow T (g*h) = braidRow T g*braidRow T h :=
  (braidRow_tracks T (g*h)).unique ((braidRow_tracks T h).cat (braidRow_tracks T g))

theorem braidRow_one (m : ℕ) : braidRow T (1 : Disk m) = 1 :=
  (braidRow_tracks T 1).unique (track_refl (letters k D) T m (row m))

/-- The element of a braid. -/
def value {m : ℕ} (g : Disk m) : Pow k D m := unroll m (braidRow T g ((unroll m).symm 1))

/-- The braids which act by left multiplication. -/
def Regular {m : ℕ} (g : Disk m) : Prop :=
  ∀ x, unroll m (braidRow T g x) = value T g*unroll m x

theorem Regular.mul {m : ℕ} {g : Disk m} (hg : Regular T g) (h : Disk m) :
    value T (g*h) = value T g*value T h := by
  rw [value,braidRow_mul]
  exact hg _

theorem value_one (m : ℕ) : value T (1 : Disk m) = 1 := by
  rw [value,braidRow_one]
  exact (unroll m).apply_symm_apply 1

theorem Regular.one (m : ℕ) : Regular T (1 : Disk m) := by
  intro x
  rw [value_one,braidRow_one,one_mul]
  rfl

theorem Regular.mul_mem {m : ℕ} {g h : Disk m} (hg : Regular T g) (hh : Regular T h) :
    Regular T (g*h) := by
  intro x
  rw [hg.mul,braidRow_mul,mul_assoc,← hh x]
  exact hg _

theorem Regular.inv {m : ℕ} {g : Disk m} (hg : Regular T g) : Regular T g⁻¹ := by
  have e : value T g*value T g⁻¹ = 1 := by rw [← hg.mul,mul_inv_cancel,value_one]
  have : IsArtinianRing (Pow k D m) := IsArtinianRing.of_finite k (Pow k D m)
  have e' : value T g⁻¹*value T g = 1 := mul_eq_one_comm.mp e
  intro x
  have q := hg (braidRow T g⁻¹ x)
  have : braidRow T g (braidRow T g⁻¹ x) = x := by
    change (braidRow T g*braidRow T g⁻¹) x = x
    rw [← braidRow_mul,mul_inv_cancel,braidRow_one]
    rfl
  rw [this] at q
  rw [q,← mul_assoc,e',one_mul]

section Twist
variable (hs : Function.Involutive (antipode k (A := D)))
include hs

theorem braidRow_twist {m a t : ℕ} (h : a+t ≤ m) (x : (wordOf (letters k D) (row m)).X) :
    unroll m (braidRow T (DiskBraids.twist m a t) x) = turn T a t m*unroll m x := by
  obtain ⟨f,hf,e⟩ := tracks_turn (letters k D) T hs (row m) List.length_replicate h
  rw [(braidRow_tracks T _).unique hf,e,unroll_act]

theorem value_twist {m a t : ℕ} (h : a+t ≤ m) : value T (DiskBraids.twist m a t) = turn T a t m := by
  rw [value,braidRow_twist T hs h,LinearEquiv.apply_symm_apply,mul_one]

theorem regular_ordered {m : ℕ} (g : Disk m) (hg : g ∈ ordered m) : Regular T g := by
  have mem := ordered_le_twists hg
  clear hg
  induction mem using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨l,t,h,rfl⟩ := hg
    intro x
    rw [value_twist T hs h,braidRow_twist T hs h]
  | one => exact Regular.one T m
  | mul g h _ _ hg hh => exact hg.mul_mem T hh
  | inv g _ hg => exact hg.inv T

/-- The ordered braids by elements of the tensor power. -/
def ordinary (m : ℕ) : ordered m →* Pow k D m where
  toFun g := value T g.val
  map_one' := value_one T m
  map_mul' g h := (regular_ordered T hs g.val g.property).mul T h.val

/-- The turns of the frames. -/
def curlUnit : Dˣ := ⟨T.curl,T.twist,T.curl_twist hs,T.twist_curl hs⟩

/-- The motions of the strands by elements of the tensor power. -/
def motion (m : ℕ) : Motion m →* Pow k D m where
  toFun x := ordinary T hs m x.1*frames k (curlUnit T hs) m x.2
  map_one' := by
    change ordinary T hs m 1*frames k (curlUnit T hs) m 1 = 1
    rw [map_one,frames_one,one_mul]
  map_mul' x y := by
    change ordinary T hs m (x.1*y.1)*frames k (curlUnit T hs) m (x.2*y.2) = _
    have c := frames_central (curlUnit T hs) (T.curl_commute hs) x.2 (ordinary T hs m y.1)
    rw [map_mul,frames_mul,mul_assoc,← mul_assoc _ (frames k _ m x.2),← c.eq]
    simp only [mul_assoc]

theorem turn_span {m a b : ℕ} (hab : a < b) (hb : b ≤ m) :
    turn T a (b-a) m*frames k (curlUnit T hs) m (span m a b) = bit T.twist a b m := by
  induction m generalizing a b with
  | zero => omega
  | succ m ih =>
    cases a with
    | zero =>
      change block T b (m+1)*_ = diagAt b (m+1) T.twist
      rw [block,mul_assoc]
      have := curls_span (k := k) (curlUnit T hs) b (m+1)
      change curls T.curl b (m+1)*_ = 1 at this
      rw [this,mul_one]
    | succ a =>
      obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hab)
      change turn T (a+1) (b+1-(a+1)) (m+1)*frames k (curlUnit T hs) (m+1) (span (m+1) (a+1) (b+1)) =
        cons 1 (bit T.twist a b m)
      rw [frames_span,Nat.succ_sub_succ]
      change cons 1 (turn T a (b-a) m)*cons 1 _ = _
      rw [cons_mul,one_mul,ih (Nat.lt_of_succ_lt_succ hab) (Nat.le_of_succ_le_succ hb)]

theorem motion_geo {m a b : ℕ} (hab : a < b) (hb : b ≤ m) :
    motion T hs m (geoMotion m a b) = bit T.twist a b m := by
  change value T (DiskBraids.twist m a (b-a))*_ = _
  rw [value_twist T hs (by omega)]
  exact turn_span T hs hab hb

section Power
variable {r : ℕ} (hr : T.curl^r = 1)
include hr

theorem twist_power : T.twist^r = 1 := by
  have c : Commute T.curl T.twist := T.curl_commute hs T.twist
  have := c.mul_pow r
  rwa [T.curl_twist hs,one_pow,hr,one_mul,eq_comm] at this

theorem curls_power (t m : ℕ) : (curls T.curl t m : Pow k D m)^r = 1 := by
  induction m generalizing t with
  | zero => cases t <;> exact one_pow r
  | succ m ih =>
    cases t with
    | zero => exact one_pow r
    | succ t =>
      change (cons T.curl (curls T.curl t m) : Pow k D (m+1))^r = 1
      refine (Algebra.TensorProduct.tmul_pow T.curl (curls T.curl t m) r).trans ?_
      rw [hr,ih]
      rfl

theorem curls_central (t m : ℕ) (x : Pow k D m) : Commute (curls T.curl t m) x := by
  induction m generalizing t with
  | zero => cases t <;> exact Commute.one_left x
  | succ m ih =>
    cases t with
    | zero => exact Commute.one_left x
    | succ t =>
      induction x using cons_induction with
      | add x y hx hy => exact hx.add_right hy
      | tmul d b =>
        change cons _ _*cons _ _ = cons _ _*cons _ _
        rw [cons_mul,cons_mul,(T.curl_commute hs d).eq,(ih t b).eq]

theorem turn_power (a t m : ℕ) : (turn T a t m : Pow k D m)^r = 1 := by
  induction a generalizing m with
  | zero =>
    change (block T t m)^r = 1
    rw [block,((curls_central T hs hr t m _).symm).mul_pow,curls_power T hs hr,← map_pow,
      twist_power T hs hr,map_one,mul_one]
  | succ a ih =>
    cases m with
    | zero => exact one_pow r
    | succ m =>
      change (cons 1 (turn T a t m) : Pow k D (m+1))^r = 1
      refine (Algebra.TensorProduct.tmul_pow (1:D) (turn T a t m) r).trans ?_
      rw [one_pow,ih]
      rfl

theorem braidRow_pow {m : ℕ} (g : Disk m) (n : ℕ) : braidRow T (g^n) = braidRow T g^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,braidRow_one]
  | succ n ih => rw [pow_succ,pow_succ,braidRow_mul,ih]

theorem motion_power {m : ℕ} (x : Motion m) (hx : x ∈ turning m) : motion T hs m x^r = 1 := by
  obtain ⟨b,⟨g,l,t,h,e⟩,rfl⟩ | ⟨i,rfl⟩ := hx
  · rw [← map_pow]
    have q : ((b,1) : Motion m)^r = (b^r,1) := Prod.ext rfl (one_pow r)
    rw [q]
    change value T (b.val^r)*frames k (curlUnit T hs) m 1 = 1
    have tw : braidRow T (DiskBraids.twist m l t)^r = 1 := by
      have p (n : ℕ) (x) : unroll m ((braidRow T (DiskBraids.twist m l t)^n) x) =
          turn T l t m^n*unroll m x := by
        induction n generalizing x with
        | zero => rw [pow_zero,pow_zero,one_mul]; rfl
        | succ n ih =>
          rw [pow_succ,pow_succ,mul_assoc,← braidRow_twist T hs h]
          exact ih _
      apply LinearEquiv.ext
      intro x
      apply (unroll m).injective
      rw [p,turn_power T hs hr,one_mul]
      rfl
    have conj : braidRow T (b.val^r) = 1 := by
      rw [e,conj_pow,braidRow_mul,braidRow_mul,braidRow_pow T hs hr,tw,mul_one,← braidRow_mul,
        mul_inv_cancel,braidRow_one]
    rw [frames_one,mul_one,value,conj]
    exact (unroll m).apply_symm_apply 1
  · change (ordinary T hs m 1*frames k (curlUnit T hs) m _)^r = 1
    rw [map_one,one_mul]
    exact frames_pow (curlUnit T hs) (Units.ext hr) _

/-- §4.1. The twisted motions by elements of the tensor powers. -/
def rho (m : ℕ) : Twisted m r →* Pow k D m :=
  QuotientGroup.lift _ (motion T hs m) (by
    change OrderedPowers.colored (turning m) r ≤ (motion T hs m).ker
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨x,hx,rfl⟩
    exact MonoidHom.mem_ker.mpr ((map_pow (motion T hs m) x r).trans (motion_power T hs hr x hx)))

theorem rho_mk {m : ℕ} (x : Motion m) :
    rho T hs hr m (QuotientGroup.mk' _ x) = motion T hs m x := rfl

/-- The geometric twist about consecutive strands is the diagonal element of the twist. -/
theorem rho_geo {m a b : ℕ} (hab : a < b) (hb : b ≤ m) :
    rho T hs hr m (geo r m a b) = bit T.twist a b m := motion_geo T hs hab hb
end Power
end Twist
end Regular
end LeanK6.PeriodMaps.Tensor
end
