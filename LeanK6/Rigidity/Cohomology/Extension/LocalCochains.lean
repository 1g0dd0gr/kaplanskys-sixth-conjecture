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

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FunProp

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! Manuscript §4.6, j-middle extension for finite local monodromy:
augmented Alexander–Spanier complex. Arity n+1 means degree n. -/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.LocalCochains
open Finset
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 3400
set_option linter.unusedSectionVars false
variable {X Y V:Type*} [AddCommGroup V] {n:ℕ}

abbrev Terms (X V:Type*) (m:ℕ) := (Fin m→X)→V
def headPut (x:X) (f:Terms X V (n+1)):Terms X V n:=fun t=>f (Fin.cons x t)

def delta : {n:ℕ}→Terms X V n→ Terms X V (n+1)
  | 0, f=>fun v=>f (Fin.tail v)
  | _+1, f=>fun v=>f (Fin.tail v) - delta (headPut (v 0) f) (Fin.tail v)

theorem every_head {f g:Terms X V (n+1)}
    (h:∀a:X, headPut a f=headPut a g):f=g:=by
  funext v
  simpa only [headPut,Fin.cons_self_tail] using! congrFun (h (v 0)) (Fin.tail v)

@[simp] theorem head_add (a:X) (f g:Terms X V (n+1)):
    headPut a (f+g)=headPut a f+headPut a g:=rfl
@[simp] theorem head_sub (a:X) (f g:Terms X V (n+1)):
    headPut a (f-g)=headPut a f-headPut a g:=rfl
@[simp] theorem head_nil (a:X) :headPut a (0:Terms X V (n+1))=0:=rfl
@[simp] theorem head_point (a:X) (f:Terms X V 0) :headPut a (delta f)=f:=by
  funext v
  simp [headPut,delta]
@[simp] theorem head_step (a:X) (f:Terms X V (n+1)):
    headPut a (delta f)=f-delta (headPut a f):=by
  funext v
  simp only [headPut,delta,Fin.cons_zero,Fin.tail_cons,Pi.sub_apply]

@[simp] theorem delta_sub (f g:Terms X V n):delta (f-g)=delta f-delta g:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    apply every_head
    intro x
    rw [head_step,head_sub,ih,head_sub,head_step,head_step]
    abel

@[simp] theorem delta_zero:delta (0:Terms X V n)=0:=by
  simpa only [sub_self] using! delta_sub (0:Terms X V n) 0

@[simp] theorem delta_add (f g:Terms X V n):delta (f+g)=delta f+delta g:=by
  exact (sub_eq_iff_eq_add.mp (by rw [←delta_sub,add_sub_cancel_right]))

@[simp] theorem delta_delta (f:Terms X V n):delta (delta f)=0:=by
  induction n with
  | zero=>
    apply every_head
    intro x
    rw [head_step,head_point,sub_self,head_nil]
  | succ n ih=>
    apply every_head
    intro x
    rw [head_step,head_step,delta_sub,ih,sub_zero,sub_self,head_nil]

def pull (F:X→Y) (f:Terms Y V n) : Terms X V n:=fun t=>f (F ∘ t)
theorem pull_head (F:X→Y) (f:Terms Y V (n+1)) (x:X):
    headPut x (pull F f)=pull F (headPut (F x) f):=by
  funext t
  apply congrArg f
  funext i
  cases i using Fin.cases <;> simp

@[simp] theorem pull_sub (F:X→Y) (f g:Terms Y V n):pull F (f-g)=pull F f-pull F g:=rfl

theorem pull_void (F G:X→Y) (f:Terms Y V 0):pull F f=pull G f:=by
  funext t
  exact congrArg f (Subsingleton.elim _ _)

theorem pull_delta (F:X→Y) (f:Terms Y V n):pull F (delta f)=delta (pull F f):=by
  induction n with
  | zero=>
    apply every_head
    intro x
    rw [pull_head,head_point,head_point]
  | succ n ih=>
    apply every_head
    intro x
    rw [pull_head,head_step,head_step,pull_head,pull_sub,ih]

def prism (F G:X→Y) : {n:ℕ}→ Terms Y V (n+1)→ Terms X V n
  | 0, _=>0
  | _+1, f=>fun t=>pull G (headPut (G (t 0)) (headPut (F (t 0)) f)) (Fin.tail t)
    -prism F G (headPut (F (t 0)) f) (Fin.tail t)

theorem prism_step (F G:X→Y) (f:Terms Y V (n+2)) (x:X):
    headPut x (prism F G f)=pull G (headPut (G x) (headPut (F x) f))-prism F G (headPut (F x) f):=by
  funext v
  simp only [headPut,prism,Fin.cons_zero,Fin.tail_cons,Pi.sub_apply]

theorem prism_sub (F G:X→Y) (f g:Terms Y V (n+1)):
    prism F G (f-g)=prism F G f-prism F G g:=by
  induction n with
  | zero=>simp [prism]
  | succ n ih=>
    apply every_head
    intro x
    rw [prism_step,head_sub,head_sub,ih,head_sub,prism_step,prism_step]
    rw [pull_sub]
    abel

theorem prism_identity (F G:X→Y) (f:Terms Y V (n+1)):
    delta (prism F G f)+prism F G (delta f)=pull G f-pull F f:=by
  induction n with
  | zero=>
    apply every_head
    intro x
    rw [head_add,head_point,prism_step,head_step,head_sub,head_point,
      head_sub,pull_head,pull_head]
    simp only [prism,zero_add,sub_zero]
    rw [pull_sub,pull_void G F (headPut (F x) f)]
  | succ n ih=>
    apply every_head
    intro x
    rw [head_add,head_step,prism_step,prism_step,head_step,head_sub,
      head_step,prism_sub,head_sub,pull_head,pull_head,delta_sub]
    have u:=ih (headPut (F x) f)
    have b:=eq_sub_of_add_eq' u
    rw [b]
    simp only [pull_sub,pull_delta]
    abel

end LeanK6.PeriodMaps.Sphere.Geo.LocalCochains
end
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.LocalCochains
open Finset
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 3400
set_option linter.unusedSectionVars false
variable {X Y V:Type*} [AddCommGroup V] {n:ℕ}

variable {s t:Set X}
def On (s:Set X) (f g:Terms X V n):Prop:=∀x:Fin n→X,(∀i,x i∈s)→f x=g x

theorem On.head {a:X} {f g:Terms X V (n+1)} (h:On s f g) (ha:a∈s):
    On s (headPut a f) (headPut a g):=by
  intro z hz
  exact h (Fin.cons a z) (fun i=>by cases i using Fin.cases <;> simp [ha,hz])

theorem On.d {f g:Terms X V n} (h:On s f g): On s (delta f) (delta g):=by
  induction n with
  | zero=>exact fun x u=>h (Fin.tail x) (fun i=>u i.succ)
  | succ n ih=>
    intro z hz
    have h':∀i,Fin.tail z i∈s:=fun i=>hz i.succ
    simp only [delta]
    rw [h _ h',ih (h.head (hz 0)) _ h']

theorem On.pr {f g:Terms X V (n+1)} {F G:X→X}
    (h:On s f g) (a:Set.MapsTo F t s) (b:Set.MapsTo G t s):
    On t (prism F G f) (prism F G g):=by
  induction n with
  | zero=>exact fun _ _=>rfl
  | succ n ih=>
    intro z hz
    have h':∀i,Fin.tail z i∈t:=fun i=>hz i.succ
    simp only [prism]
    rw [ih (h.head (a (hz 0))) _ h']
    exact congrArg (· - _) (((h.head (a (hz 0))).head (b (hz 0)))
      (G ∘ Fin.tail z) (fun i=>b (h' i)))

theorem prism_zero (F G:X→X):prism F G (0:Terms X V (n+1))=0:=by
  simpa only [sub_self] using! prism_sub F G (0:Terms X V (n+1)) 0

theorem pr_same {F G:X→X} (f:Terms X V (n+1)) (h:Set.EqOn G F s):
    On s (prism F G f) (prism F F f):=by
  induction n with
  | zero=>exact fun _ _=>rfl
  | succ n ih=>
    intro z hz
    have h':∀i,Fin.tail z i∈s:=fun i=>hz i.succ
    have e:G ∘ Fin.tail z=F ∘ Fin.tail z:=funext fun i=>h (h' i)
    simp only [prism]
    rw [h (hz 0),ih (headPut (F (z 0)) f) _ h']
    simp only [pull,e]

def motion (F G:X→X) (f:Terms X V (n+1)):Terms X V n:=prism F G f-prism F F f

theorem motion_fixed {F G:X→X} (f:Terms X V (n+1)) (h:Set.EqOn G F s):
    On s (motion F G f) 0:=fun z hz=>sub_eq_zero.mpr (pr_same f h z hz)

theorem motion_delta {F G:X→X} {f:Terms X V (n+1)} (h:On s (delta f) 0)
    (a:Set.MapsTo F t s) (b:Set.MapsTo G t s):
    On t (delta (motion F G f)) (pull G f-pull F f):=by
  intro z hz
  have k:=h.pr a b z hz
  have r:=h.pr a a z hz
  rw [prism_zero] at k r
  have u:=congrFun (prism_identity F G f) z
  have v:=congrFun (prism_identity F F f) z
  rw [Pi.add_apply,k,Pi.zero_apply,add_zero] at u
  rw [Pi.add_apply,r,Pi.zero_apply,add_zero,sub_self,Pi.zero_apply] at v
  rw [motion,delta_sub,Pi.sub_apply,u,v,sub_zero]

theorem delta_sum {I:Type*} (u:Finset I) (w:I→ Terms X V n):
    delta (∑i∈u,w i)=∑i∈u,delta (w i):=by
  induction u using Finset.induction_on with
  | empty=>simp
  | insert a u h ih=>rw [sum_insert h,sum_insert h,delta_add,ih]

end LeanK6.PeriodMaps.Sphere.Geo.LocalCochains
end
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.LocalCochains
open Finset
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 3400
set_option linter.unusedSectionVars false
variable {X Y V:Type*} [AddCommGroup V] {n:ℕ}

variable [TopologicalSpace X] {s t:Set X}
def Equivalent (s:Set X) (f g:Terms X V n):Prop:=
  ∀x∈s,∃W:Set X,IsOpen W ∧ x∈W ∧ On W f g

/-- Augmented Alexander–Spanier cohomology vanishes at arity n+1.
For n=0 this includes connectedness. -/
def Sound (V:Type*) [AddCommGroup V] (s:Set X) (n:ℕ):Prop:=
  ∀f:Terms X V (n+1), Equivalent s (delta f) 0→∃g:Terms X V n,Equivalent s (delta g) f

variable {f g h u:Terms X V n}

theorem Equivalent.symm (e:Equivalent s f g):Equivalent s g f:=by
  intro x a
  obtain ⟨w,o,b,k⟩:=e x a
  exact ⟨w,o,b,fun z i=>(k z i).symm⟩

theorem Equivalent.steady (s:Set X) (f:Terms X V n):Equivalent s f f:=
  fun _ _=>⟨Set.univ,isOpen_univ,Set.mem_univ _,fun _ _=>rfl⟩

theorem Equivalent.mono (e:Equivalent s f g) (h:t⊆s):Equivalent t f g:=
  fun x a=>e x (h a)

theorem Equivalent.chain (e:Equivalent s f g) (r:Equivalent s g h):Equivalent s f h:=by
  intro x a
  obtain ⟨w,o,b,k⟩:=e x a
  obtain ⟨v,p,c,l⟩:=r x a
  exact ⟨w∩v,o.inter p,⟨b,c⟩,fun z i=>(k z fun j=>(i j).1).trans (l z fun j=>(i j).2)⟩

theorem Equivalent.minus (e:Equivalent s f g) (r:Equivalent s h u):Equivalent s (f-h) (g-u):=by
  intro x a
  obtain ⟨w,o,b,k⟩:=e x a
  obtain ⟨v,p,c,l⟩:=r x a
  exact ⟨w∩v,o.inter p,⟨b,c⟩,fun z i=>congrArg₂ (·-·)
    (k z fun j=>(i j).1) (l z fun j=>(i j).2)⟩

theorem Equivalent.d (e:Equivalent s f g):Equivalent s (delta f) (delta g):=by
  intro x a
  obtain ⟨w,o,b,k⟩:=e x a
  exact ⟨w,o,b,k.d⟩

theorem Equivalent.union (e:Equivalent s f g) (r:Equivalent t f g):Equivalent (s∪t) f g:=
  fun x h=>h.elim (e x) (r x)

theorem Equivalent.sum {I:Type*} (a:Finset I) (f g:I→Terms X V n)
    (h:∀i∈a,Equivalent s (f i) (g i)):Equivalent s (∑i∈a,f i) (∑i∈a,g i):=by
  induction a using Finset.induction_on with
  | empty=>simp only [sum_empty]; exact Equivalent.steady _ _
  | insert b a hb ih=>
    rw [sum_insert hb,sum_insert hb]
    intro x u
    obtain ⟨w,o,j,k⟩:=h b (mem_insert_self _ _) x u
    obtain ⟨v,p,c,l⟩:=ih (fun i hi=>h i (mem_insert_of_mem hi)) x u
    exact ⟨w∩v,o.inter p,⟨j,c⟩,fun z i=>congrArg₂ (·+·)
      (k z fun j=>(i j).1) (l z fun j=>(i j).2)⟩

end LeanK6.PeriodMaps.Sphere.Geo.LocalCochains
end
