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

public import LeanK6.Rigidity.Cohomology.Extension.LocalCochains
public import LeanK6.Rigidity.Cohomology.Boxes.Radial
public import LeanK6.Rigidity.Cohomology.Boxes.Subdivide
public import LeanK6.Rigidity.Cohomology.Boxes.Glue
public import LeanK6.Rigidity.Cohomology.Boxes.Facets
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.LocalCochains
open Finset
open scoped Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 3400
set_option linter.unusedSectionVars false
variable {X Y V:Type*} [AddCommGroup V] {n:ℕ}

variable [TopologicalSpace X] {s:Set X} {f:Terms X V (n+1)}

/-- A finite chain of small prisms, with a correction at stationary vertices. -/
theorem segment (J:ℕ) (T:ℕ→X→X)
    (h:∀i<J,∀x∈s,∃W:Set X,IsOpen W ∧ x∈W ∧ ∃O:Set X,On O (delta f) 0 ∧
      Set.MapsTo (T i) W O ∧ Set.MapsTo (T (i+1)) W O):
    ∃g:Terms X V n,Equivalent s (delta g) (pull (T J) f-pull (T 0) f) ∧
      ∀U:Set X,(∀i,Set.EqOn (T i) (T 0) U)→On U g 0:=by
  let b:=fun i=>motion (T i) (T (i+1)) f
  refine ⟨∑i∈range J,b i,?_,?_⟩
  · have e:∀i∈range J,Equivalent s (delta (b i)) (pull (T (i+1)) f-pull (T i) f):=by
      intro i hi x hx
      obtain ⟨W,o,j,O,a,u,v⟩:=h i (mem_range.mp hi) x hx
      exact ⟨W,o,j,motion_delta a u v⟩
    have k:=Equivalent.sum (range J) (fun i=>delta (b i))
      (fun i=>pull (T (i+1)) f-pull (T i) f) e
    rw [delta_sum]
    simpa only [sum_range_sub (fun i=>pull (T i) f)] using! k
  intro U hu t ht
  rw [Finset.sum_apply t (range J) b]
  exact sum_eq_zero fun i _=>motion_fixed f
    (show Set.EqOn (T (i+1)) (T i) U from fun x xh=>(hu _ xh).trans (hu _ xh).symm) t ht

def limit (b:ℕ→ Terms X V n) : Terms X V n:=fun z=>
  if h:∃v:V,∃N:ℕ,∀m≥N,(∑i∈range m,b i) z=v then h.choose else 0

theorem at_limit {b:ℕ→ Terms X V n} {U:Set X} {N:ℕ} (h:∀m≥N,On U (b m) 0):
    On U (limit b) (∑i∈range N,b i):=by
  intro z hz
  have k:∀m≥N,(∑i∈range m,b i) z=(∑i∈range N,b i) z:=by
    intro m hm
    induction m,hm using Nat.le_induction with
    | base=>rfl
    | succ m h' ih=>rw [sum_range_succ,Pi.add_apply,h _ h' _ hz,Pi.zero_apply,add_zero,ih]
  have e:∃v:V,∃N:ℕ,∀m≥N,(∑i∈range m,b i) z=v:=⟨_,N,k⟩
  rw [limit,dite_eq_left e]
  obtain ⟨d,p⟩:=e.choose_spec
  exact (p _ (le_max_left d N)).symm.trans (k _ (le_max_right d N))

theorem gather (b:ℕ→ Terms X V n) (T:ℕ→X→X)
    (e:∀i,Equivalent s (delta (b i)) (pull (T (i+1)) f-pull (T i) f))
    (stop:∀x∈s,∃W:Set X,IsOpen W ∧ x∈W ∧ ∃N:ℕ,
       Set.EqOn (T N) id W ∧ ∀m≥N,On W (b m) 0):
    Equivalent s (delta (limit b)) (f-pull (T 0) f):=by
  intro x hx
  obtain ⟨W,o,k,N,t,h⟩:=stop x hx
  have p:=Equivalent.sum (range N) (fun i=>delta (b i))
    (fun i=>pull (T (i+1)) f-pull (T i) f) (fun i _=>e i)
  rw [←delta_sum,sum_range_sub (fun i=>pull (T i) f)] at p
  obtain ⟨U,u,z,q⟩:=p x hx
  refine ⟨W∩U,o.inter u,⟨k,z⟩,?_⟩
  intro y hy
  have r:T N ∘ y=y:=funext fun i=>t (hy i).1
  rw [(at_limit h).d y (fun i=>(hy i).1),q y (fun i=>(hy i).2)]
  simp only [Pi.sub_apply,pull,r]

theorem settle (a:X) (ha:a∈s) (e:Equivalent s (delta f) 0)
    (b:Terms X V n) (h:Equivalent s (delta b) (f-pull (fun _=>a) f)):
    ∃g:Terms X V n,Equivalent s (delta g) f:=by
  let u:X→X:=fun _=>a
  have k:delta (pull u f)=0:=by
    obtain ⟨W,o,j,p⟩:=e a ha
    rw [←pull_delta]
    funext x
    exact p (u ∘ x) (fun _=>j)
  have l:delta (headPut a (pull u f))=pull u f:=by
    have r:=head_step a (pull u f)
    rw [k,head_nil] at r
    exact (sub_eq_zero.mp r.symm).symm
  refine ⟨b+headPut a (pull u f),?_⟩
  rw [delta_add,l]
  intro x hx
  obtain ⟨W,o,j,r⟩:=h x hx
  exact ⟨W,o,j,fun z hz=>by rw [Pi.add_apply,r z hz,Pi.sub_apply,sub_add_cancel]⟩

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

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s:Set E}

theorem sounds (o:IsOpen s) (v:Convex ℝ s) (b:Bornology.IsBounded s) (a:s.Nonempty) :
    Sound V s n:=by
  obtain ⟨y,hy⟩:=a
  obtain ⟨T,t,c,k,fixed⟩:=Steps.exhaustion o v b hy
  intro f h
  have hh:=h
  choose! O wo oo stop using hh
  have pieces (i:ℕ):∃g:Terms E V n,
      Equivalent s (delta g) (pull (T (i+1)) f-pull (T i) f) ∧
      ∀U:Set E,Set.EqOn (T (i+1)) (T i) U→On U g 0:=by
    obtain ⟨A,ca,sa,ta⟩:=k i
    obtain ⟨B,cb,sb,tb⟩:=k (i+1)
    obtain ⟨m,_,u,h0,h1,const,_,near⟩:=Steps.subdivide o v
      (O:=O) (fun x hx=>⟨wo x hx,oo x hx⟩) (c i) (c (i+1))
      (ca.union cb) (Set.union_subset sa sb)
      (fun _ hx=>Or.inl (ta hx)) (fun _ hx=>Or.inr (tb hx))
    have pass (l:ℕ) (p:l<m) (x:E) (hx:x∈s):
        ∃W:Set E,IsOpen W ∧ x∈W ∧ ∃D:Set E,On D (delta f) 0 ∧
          Set.MapsTo (u l) W D ∧ Set.MapsTo (u (l+1)) W D:=by
      obtain ⟨W,a,r,z,zs,q,q'⟩:=near l p x hx
      exact ⟨W,a,r,O z,stop z zs,q,q'⟩
    obtain ⟨g,hg,ug⟩:=segment m u pass
    rw [h0,h1] at hg
    exact ⟨g,hg,fun U hU=>ug U fun l x hx=>(const x (hU hx).symm l).trans
      (congrFun h0 x).symm⟩
  choose g e u using pieces
  apply settle y hy h (limit g)
  have last:∀x∈s,∃W:Set E,IsOpen W ∧ x∈W ∧ ∃N:ℕ,
       Set.EqOn (T N) id W ∧ ∀m≥N,On W (g m) 0:=by
    intro x hx
    obtain ⟨W,o',hw,N,r⟩:=fixed x hx
    refine ⟨W,o',hw,N,fun _ a=>r N le_rfl _ a,?_⟩
    exact fun m hm=>u m W fun x a=>(r _ (Nat.le_succ_of_le hm) x a).trans (r _ hm x a).symm
  have q:=gather g T e last
  rwa [funext t] at q

variable [MetricSpace X] {U W:Set X}

theorem match_all (o:IsOpen U) (p:IsOpen W) (ne:(U∩W).Nonempty)
    {f g:Terms X V n} (h:Equivalent (U∩W) f g):
    ∃q:Terms X V n,Equivalent U q f ∧ Equivalent W q g:=by
  cases n with
  | zero=>
    obtain ⟨x,hx⟩:=ne
    obtain ⟨A,_,_,c⟩:=h x hx
    have a:f=g:=by funext y; exact c y fun i=>Fin.elim0 i
    exact ⟨f,Equivalent.steady _ _,a ▸ Equivalent.steady _ _⟩
  | succ n=>exact patch o p h

theorem joined (o:IsOpen U) (p:IsOpen W) (ne:(U∩W).Nonempty)
    (u:Sound V U n) (w:Sound V W n)
    (k:∀m:ℕ,n=m+1→Sound V (U∩W) m):Sound V (U∪W) n:=by
  intro f h
  obtain ⟨a,e⟩:=u f (h.mono Set.subset_union_left)
  obtain ⟨b,d⟩:=w f (h.mono Set.subset_union_right)
  have meet:= (e.mono (t:=U∩W) Set.inter_subset_left).chain
    (d.symm.mono Set.inter_subset_right)
  suffices c:∃z:Terms X V n,delta z=0 ∧ Equivalent (U∩W) z (a-b) by
    obtain ⟨z,dz,hz⟩:=c
    have hz':Equivalent (U∩W) (a-z) b:=by
      have r:=(Equivalent.steady (U∩W) a).minus hz
      rwa [sub_sub_cancel] at r
    obtain ⟨q,l,r⟩:=match_all o p ne hz'
    have l':=l.d
    rw [delta_sub,dz,sub_zero] at l'
    exact ⟨q,(l'.chain e).union (r.d.chain d)⟩
  cases n with
  | zero=>
    obtain ⟨x,hx⟩:=ne
    obtain ⟨A,_,ax,c⟩:=meet x hx
    have ab:a=b:=by
      have y:=c (fun _:Fin 1=>x) (fun _=>ax)
      funext z
      rw [Subsingleton.elim z (Fin.tail (fun _:Fin 1=>x))]
      exact y
    rw [ab,sub_self]
    exact ⟨0,delta_zero,Equivalent.steady _ _⟩
  | succ n=>
    have y:Equivalent (U∩W) (delta (a-b)) 0:=by
      rw [delta_sub]
      simpa only [sub_self] using! meet.minus (Equivalent.steady (U∩W) (delta b))
    obtain ⟨z,r⟩:=k n rfl _ y
    exact ⟨delta z,delta_delta _,r⟩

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

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {I:Type*}

theorem nerve (s:Finset I) (F:I→Set E) (ne:s.Nonempty)
    (o:∀i∈s, IsOpen (F i)) (c:∀i∈s,Convex ℝ (F i))
    (b:∀i∈s,Bornology.IsBounded (F i))
    (h:∀t:Finset I,t⊆s→t.card≤n+2→(⋂i∈t,F i).Nonempty):
    Sound V (⋃i∈s,F i) n:=by
  induction s using Finset.induction_on generalizing F n with
  | empty=>exact False.elim (Finset.not_nonempty_empty ne)
  | insert i s hi ih=>
    have a:i∈insert i s:=mem_insert_self i s
    have single: (F i).Nonempty:=by
      simpa only [Finset.mem_singleton,Set.iInter_iInter_eq_left] using!
        h {i} (singleton_subset_iff.mpr a) (by simp)
    have ok:Sound V (F i) n:=sounds (o i a) (c i a) (b i a) single
    rw [Finset.set_biUnion_insert]
    by_cases p:s.Nonempty
    · have sub:s⊆insert i s:=subset_insert i s
      have o':IsOpen (⋃i∈s,F i):=isOpen_iUnion fun j=>isOpen_iUnion fun u=>o _ (sub u)
      have meet:(F i∩⋃j∈s,F j).Nonempty:=by
        obtain ⟨j,z⟩:=p
        obtain ⟨x,hx⟩:=h {i,j} (insert_subset a (singleton_subset_iff.mpr (sub z)))
          (by have e:=card_insert_le i {j};rw [card_singleton] at e;omega)
        exact ⟨x,Set.mem_iInter₂.mp hx i (by simp),
          Set.mem_iUnion₂.mpr ⟨j,z,Set.mem_iInter₂.mp hx j (by simp)⟩⟩
      have r:=ih (n:=n) F p (fun j u=>o _ (sub u)) (fun j u=>c _ (sub u))
        (fun j u=>b _ (sub u)) (fun t u=>h t (u.trans sub))
      apply joined (o i a) o' meet ok r
      intro m eq
      rw [Set.inter_iUnion]
      simp_rw [Set.inter_iUnion]
      refine ih (n:=m) (fun j=>F i∩F j) p
        (fun j u=>(o i a).inter (o j (sub u)))
        (fun j u=>(c i a).inter (c j (sub u)))
        (fun j _=>(b i a).subset Set.inter_subset_left) ?_
      intro t ht z
      obtain ⟨x,hx⟩:=h (insert i t) (insert_subset a (ht.trans sub))
        (by have e:=card_insert_le i t;omega)
      exact ⟨x,Set.mem_iInter₂.mpr fun j u=>⟨Set.mem_iInter₂.mp hx _ (mem_insert_self i t),
        Set.mem_iInter₂.mp hx _ (mem_insert_of_mem u)⟩⟩
    · simpa [Finset.not_nonempty_iff_eq_empty.mp p] using! ok

theorem punctured [Fintype I] [Nonempty I] {F:Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {D:Set (I→ℂ)} {U:Set F}
    (o:IsOpen D) (c:Convex ℝ D) (z:0∈D) (b:Bornology.IsBounded D)
    (u:IsOpen U) (v:Convex ℝ U) (a:U.Nonempty) (r:Bornology.IsBounded U)
    (degree:n+1<2*Fintype.card I):
    Sound V ((D \ {0}) ×ˢ U) n:=by
  obtain ⟨T,j,cover,criterion⟩:=Facets.cover_prod o c z u v a
  have inside (i:Option (I⊕I)):T i⊆D ×ˢ U:=by
    intro x hx
    have e:x∈(⋃i,T i):=Set.mem_iUnion.mpr ⟨i,hx⟩
    rw [cover] at e
    exact ⟨e.1.1,e.2⟩
  have enough:∀s:Finset (Option (I⊕I)),s⊆univ→s.card≤n+2→(⋂i∈s,T i).Nonempty:=by
    intro s _ m
    apply (criterion (s:Set (Option (I⊕I)))).mpr
    intro hs
    have r:s=univ:=Finset.coe_inj.mp (by simpa using! hs)
    rw [r,card_univ,Fintype.card_option,Fintype.card_sum] at m
    omega
  have goal:Sound V (⋃i∈(univ:Finset (Option (I⊕I))),T i) n:=nerve
    univ T univ_nonempty (fun i _=>(j i).1) (fun i _=>(j i).2)
    (fun i _=>(b.prod r).subset (inside i)) enough
  simpa only [Finset.mem_univ,Set.iUnion_true,cover] using! goal

end LeanK6.PeriodMaps.Sphere.Geo.LocalCochains
end
