const {chromium}=require('playwright-core'),path=require('node:path'),{pathToFileURL}=require('node:url'),ok=require('node:assert/strict');
(async()=>{
  const expected=require('./source-revision.json').commit;
  const b=await chromium.launch({headless:true});
  try{
    for(const width of [1280,390]){
      const p=await b.newPage({viewport:{width,height:844},reducedMotion:width===390?'reduce':'no-preference'});
      const errors=[];p.on('pageerror',e=>errors.push(e.message));p.setDefaultTimeout(4600);
      await p.goto(pathToFileURL(path.resolve('proof-graph.html')).href);
      if(width===390)ok.equal(await p.evaluate(()=>turn),0);
      else await p.waitForFunction(()=>turn>.003);
      await p.locator('#reset').click();ok.equal(await p.evaluate(()=>turn),0);
      const labels=await p.locator('.target').all();
      ok.equal(labels.length,31);
      // Exercise live screen coordinates, including positions that leave
      // the original caption's clickable area during the turn.
      const inspect=async()=>p.evaluate(()=>{
        const out=[],box=canvas.getBoundingClientRect(),h=mobile.matches?1980:864;
        for(const n of scene.labels){
          const b=targets.get(n.i),rect=b.getBoundingClientRect();
          const y=box.top+box.height*n.y0/h,x=rect.left+rect.width/2;
          if(Math.abs(rect.top+rect.height/2-y)>1||document.elementFromPoint(x,y)!==b)
            throw Error('Detached hit area '+n.text);
          out.push({x,y,id:n.theorem})
        }
        return out
      });
      const initialScroll=await p.evaluate(()=>window.scrollY);
      const front=await inspect(),moved=new Set();
      for(let j=0;j<labels.length;j++){
        await p.locator('#angle').evaluate((el,j)=>{
          el.value=String((15+17*j)%360);el.dispatchEvent(new Event('input'))
        },j);
        const rows=await inspect();
        for(const [k,t] of rows.entries())if(Math.abs(t.y-front[k].y)>1)moved.add(k);
        const {x,y,id}=rows[j];
        await p.mouse.click(x,y);
        ok.equal(await p.locator('#name').textContent(),id);
        ok((await p.locator('#source').getAttribute('href')).includes('#L'));
        ok((await p.locator('#snippet').textContent()).includes(id.split('.').at(-1)));
        await p.locator('#close').click()
      }
      ok.equal(moved.size,labels.length);
      await p.locator('#companions').click();
      ok.equal(await p.locator('#results button').count(),3914);
      await p.locator('#query').fill('ForceLoop.');
      ok.equal(await p.locator('#results button').count(),1821);
      await p.locator('#query').fill('DualPrimal.');
      ok.equal(await p.locator('#results button').count(),1735);
      for (const [term,source,body] of [
        ['GlobalStrip.exact_field', 'GlobalStrip.lean#L75', 'u = leftPair ∧ v = rightPair ∧ z = solution'],
        ['LayerOrder.role_effect', 'LayerOrder.lean#L73', 'd/(2+2*d) < 1/2'],
        ['Receiver.switch', 'Receiver.lean#L26', 'Ends D (D+N)'],
        ['AxialShear.equilibrium', 'AxialShear.lean#L63', 'work (field G l w p)'],
        ['Elasticity.nonmatching_dn', 'Elasticity.lean#L196', 'imbalance P N D f g p z = 0'],
        ['ForceLoop.CompareModels.finite_iff', 'Interfaces/ForceLoop.lean#L29709', 'BetterAtStop a b r p q u v'],
        ['ForceLoop.ForcePath.ordered_iff', 'Interfaces/ForceLoop.lean#L28571', 'k^2+(max k g)^2'],
        ['ForceLoop.ForcePath.exact_cut', 'Interfaces/ForceLoop.lean#L28790', '∃! c'],
        ['ForceLoop.Condensed.Patch.Lift.family', 'Interfaces/ForceLoop.lean#L29070', '‖x t-z‖ ≤ ε'],
        ['ForceLoop.Restart.schedule_iff', 'Interfaces/ForceLoop.lean#L26459', 'AllRuns k g δ'],
        ['ForceLoop.Condensed.Patch.tangent_quadratic', 'Interfaces/ForceLoop.lean#L29539', 'multiplier M*t'],
        ['ForceLoop.ProbePoint.three_amplitudes', 'Interfaces/ForceLoop.lean#L26072', 'directionLimit A (-τ)'],
        ['ForceLoop.Proxy.local_acceptance', 'Interfaces/ForceLoop.lean#L24613', '‖y-z‖ ≤ ε'],
        ['ForceLoop.Condensed.Patch.fitted_restart', 'Interfaces/ForceLoop.lean#L27280', '33/3500'],
        ['DualPrimal.critical_weight_iff', 'Interfaces/DualPrimal.lean#L23940', 'axisRates j w g'],
        ['DualPrimal.critical_weight_profile', 'Interfaces/DualPrimal.lean#L24815', '1/(4*w k)'],
        ['DualPrimal.critical_weight_three', 'Interfaces/DualPrimal.lean#L26980', 'threeWeight t/a'],
        ['DualPrimal.budget_window_enclosure', 'Interfaces/DualPrimal.lean#L29367', 'budgetWindow e q t n'],
        ['DualPrimal.passive_rate_minimax', 'Interfaces/DualPrimal.lean#L18417', '(1-2*ω) ω 1 (c/Real.sqrt 165) g'],
        ['DualPrimal.passive_trace_discontinuous', 'Interfaces/DualPrimal.lean#L18292', '¬ ContinuousAt f 1'],
        ['DualPrimal.passive_five_corners', 'Interfaces/DualPrimal.lean#L18391', 'z = 165*(28/4621)'],
        ['DualPrimal.passive_optimal_relaxation', 'Interfaces/DualPrimal.lean#L18445', 'passiveBest c ↔ ω = passiveRelax c'],
        ['DualPrimal.shear_counterexample', 'Interfaces/DualPrimal.lean#L18505', 'passiveSix (9/5)^2 < 74/125'],
        ['DualPrimal.nested_counterexample', 'Interfaces/DualPrimal.lean#L18643', '(∀ k, 0 < a k ∧ 0 < b k)'],
        ['DualPrimal.nested_pair_iff', 'Interfaces/DualPrimal.lean#L18733', 'z = u ∧ v = u ↔ Tendsto a atTop (𝓝 0)'],
        ['DualPrimal.polar_critical', 'Interfaces/DualPrimal.lean#L19082', '∀ B : ℝ, obliqueFailure g B ↔'],
        ['DualPrimal.polar_cost_bracket', 'Interfaces/DualPrimal.lean#L18872', '1545988830143/100000000000 < (2+4/(2+r))^2 + 25*r^2'],
        ['DualPrimal.reflection_gap', 'Interfaces/DualPrimal.lean#L23012', '¬ spectralFailure t g B'],
        ['DualPrimal.drift_product', 'Interfaces/DualPrimal.lean#L23119', 'driftChange (t i) (t (i+1))'],
        ['DualPrimal.schedule_penalty', 'Interfaces/DualPrimal.lean#L23203', '((1-G^2)/v^2)'],
        ['DualPrimal.switch_dimensional_iff', 'Interfaces/DualPrimal.lean#L22303', '(∀ i, measuredExchange e q t B (u i) (u (i+1)))'],
        ['DualPrimal.switch_weighted_window', 'Interfaces/DualPrimal.lean#L22158', '¬ spectralFailure 2 2 23'],
        ['DualPrimal.schedule_saddle', 'Interfaces/DualPrimal.lean#L22547', '(r-exchangeChoice B)^2'],
        ['DualPrimal.schedule_minimax', 'Interfaces/DualPrimal.lean#L22686', 'schedule_gain b (schedule_best b) n'],
        ['DualPrimal.redundant_equal', 'Interfaces/DualPrimal.lean#L22849', 'redundant_gain w (fun _ => l) t B'],
        ['DualPrimal.redundant_suboptimal', 'Interfaces/DualPrimal.lean#L22912', 'redundant_spectral w (fun _ => l) t B'],
        ['DualPrimal.return_threshold', 'Interfaces/DualPrimal.lean#L19770', 'Returns t B ↔ 4*(t+1) ≤ B'],
        ['DualPrimal.exchange_optimal', 'Interfaces/DualPrimal.lean#L20104', 'exchangeGain B (exchangeChoice B) < exchangeGain B w'],
        ['DualPrimal.uniform_exchange_decay_iff', 'Interfaces/DualPrimal.lean#L20924', 'UniformExchangeDecay e t B ↔ B < 4*(t+1)'],
        ['DualPrimal.measured_spectral_threshold', 'Interfaces/DualPrimal.lean#L20634', 'measuredSpectralFailure e q t B ↔ min'],
        ['DualPrimal.measured_gain_threshold', 'Interfaces/DualPrimal.lean#L20663', 'measuredGainFailure e q t B ↔ q j'],
        ['DualPrimal.allocation_optimal', 'Interfaces/DualPrimal.lean#L21794', 'F = allocationValue k c τ → allocationShape k c τ w'],
        ['DualPrimal.allocation_concavity', 'Interfaces/DualPrimal.lean#L21912', 'let u := allocationRetained k c'],
        ['DualPrimal.spectral_critical', 'Interfaces/DualPrimal.lean#L19223', 'spectralFailure t g B ↔ min'],
        ['DualPrimal.gain_window_exists', 'Interfaces/DualPrimal.lean#L19506', 'gainFailure t g B ∧ ¬ spectralFailure t g B'],
        ['DualPrimal.completion_counterexample', 'Interfaces/DualPrimal.lean#L19595', 'completionCost (-3) 0 0 0 = 19'],
        ['DualPrimal.completion_family_root', 'Interfaces/DualPrimal.lean#L19624', '∃! r : ℝ, b = a*(r^3+2*r)'],
        ['DualPrimal.design_quad_exact', 'Interfaces/DualPrimal.lean#L12676', 'then quadScore x else 400/529'],
        ['DualPrimal.frontier_examples', 'Interfaces/DualPrimal.lean#L13139', '(36/109)) (80/109)'],
        ['DualPrimal.triple_frontier', 'Interfaces/DualPrimal.lean#L14527', 'tripleStrength d) (tripleScore d)'],
        ['DualPrimal.joint_corner_finite_test', 'Interfaces/DualPrimal.lean#L16989', 'cornerRatio k / (1 + h i))^2 * thresholdMass'],
        ['DualPrimal.joint_corner_sharp_redundant', 'Interfaces/DualPrimal.lean#L17517', '(∀ i, 1 < s i) ∧ {d | jointCorner n s d}.Finite'],
        ['DualPrimal.step_six_iff', 'Interfaces/DualPrimal.lean#L17761', 'Real.sqrt 165 * ε / 4 ≤ τ'],
        ['DualPrimal.finite_peak_characterization','Interfaces/DualPrimal.lean#L6035','profileStationary'],
        ['DualPrimal.finite_peak_moves','Interfaces/DualPrimal.lean#L6138','profileMaximizer'],
        ['DualPrimal.second_shift_limit','Interfaces/DualPrimal.lean#L6207','5992704'],
        ['DualPrimal.phase_physical_extrema','Interfaces/DualPrimal.lean#L8663','phaseSpectrum'],
        ['DualPrimal.phase_no_continuous_selection','Interfaces/DualPrimal.lean#L7476','ContinuousWithinAt'],
        ['DualPrimal.phase_mixed_all_rank_two','Interfaces/DualPrimal.lean#L8047','phaseMixed'],
        ['DualPrimal.reference_envelope_interval','Interfaces/DualPrimal.lean#L8394','143/150'],
        ['DualPrimal.physical_peak_values','Interfaces/DualPrimal.lean#L8894','physicalSlope'],
        ['DualPrimal.growth_curvature_anchor','Interfaces/DualPrimal.lean#L9091','91/864'],
        ['DualPrimal.reference_curvature_sharp','Interfaces/DualPrimal.lean#L9189','5075/36501'],
        ['DualPrimal.reflection_minimax_gap','Interfaces/DualPrimal.lean#L9398','reflectionPlane'],
        ['DualPrimal.trace_two_blocks','Interfaces/DualPrimal.lean#L9524','blockGuarantees'],
        ['DualPrimal.trace_full','Interfaces/DualPrimal.lean#L9505','blockGuarantees'],
        ['DualPrimal.bounded_thresholds','Interfaces/DualPrimal.lean#L4734','fittedWindow'],
        ['DualPrimal.bounded_bddc','Interfaces/DualPrimal.lean#L5001','cornerSpectrum'],
        ['DualPrimal.sharp_excess','Interfaces/DualPrimal.lean#L5560','IsLUB'],
        ['DualPrimal.filter_identity','Interfaces/DualPrimal.lean#L5903','softFilter'],
        ['DualPrimal.sharp_profile_limit','Interfaces/DualPrimal.lean#L5859','scaledDiscrepancies'],
        ['DualPrimal.two_weight_gap','Interfaces/DualPrimal.lean#L4005','DirectionalBound'],
        ['DualPrimal.optimal_links','Interfaces/DualPrimal.lean#L3866','linkChoice'],
        ['DualPrimal.minimax_matrices','Interfaces/DualPrimal.lean#L3314','AgainstMatrices'],
        ['DualPrimal.twin_deluxe','Interfaces/DualPrimal.lean#L3341','FaceTop'],
        ['DualPrimal.spectral_obstruction','Interfaces/DualPrimal.lean#L2934','observed'],
        ['DualPrimal.optimal_grid','Interfaces/DualPrimal.lean#L2317','OptimalSpectrum'],
        ['DualPrimal.minimax_grid','Interfaces/DualPrimal.lean#L1542','balanced'],
        ['DualPrimal.mirror_bddc','Interfaces/DualPrimal.lean#L862','SpectralRatio'],
        ['DualPrimal.primal_dual','Interfaces/DualPrimal.lean#L311','rootMultiplicity'],
        ['ColumnCut.patch_schedule','Columns/ColumnCut.lean#L1364','terminalErrors']]) {
        await p.locator('#query').fill(term);
        await p.locator('#results').getByRole('button',{name:term,exact:true}).click();
        ok((await p.locator('#source').getAttribute('href')).endsWith('/References/'+source));
        ok((await p.locator('#snippet').textContent()).includes(body));
        await p.locator('#close').click();
        await p.locator('#companions').click();
      }
      await p.locator('#query').fill('ColumnCut.');
      ok.equal(await p.locator('#results button').count(),71);
      await p.locator('#query').fill('ColumnCut.attained_schedule');
      await p.locator('#results button').click();
      ok((await p.locator('#source').getAttribute('href')).endsWith('/References/Columns/ColumnCut.lean#L1099'));
      ok((await p.locator('#snippet').textContent()).includes('terminalErrors'));
      await p.locator('#close').click();
      await p.locator('#companions').click();
      await p.locator('#query').fill('ColumnCut.grounded_cut');
      await p.locator('#results button').click();
      ok.equal(await p.locator('#source').getAttribute('href'),'https://github.com/cyhcyh070126-bot/Lean-DDM/blob/'+expected+'/References/Columns/ColumnCut.lean#L443');
      ok((await p.locator('#snippet').textContent()).includes('IsGreatest'));
      await p.locator('#close').click();
      await p.locator('#companions').click();
      await p.locator('#query').fill('PoissonFour.one_step');
      await p.locator('#results button').click();
      ok((await p.locator('#source').getAttribute('href')).endsWith('/References/PoissonFour.lean#L88'));
      await p.locator('#proofs').getByText('PoissonFour.exact_radius',{exact:true}).click();
      ok.equal(await p.locator('#name').textContent(),'PoissonFour.exact_radius');
      await p.locator('#proofs').getByText('PoissonFour.one_step',{exact:true}).click();
      ok.equal(await p.locator('#name').textContent(),'PoissonFour.one_step');
      await p.locator('#close').click();
      await p.locator('#reset').click();
      // Returning focus from the dialog can scroll a tall phone layout.
      // Compare all hit targets at the same viewport origin after reset.
      await p.evaluate(y=>window.scrollTo({top:y,behavior:"instant"}),initialScroll);
      ok.deepEqual(await inspect(),front);
      await p.locator('#find').click();ok.equal(await p.locator('#results button').count(),6263);
      await p.locator('#query').fill('DDM.Schur.condensation');
      await p.getByText('DDM.Schur.condensation',{exact:true}).first().click();
      await p.locator('#more').click();ok((await p.locator('#results button').count())>1);
      await p.keyboard.press('Escape');
      const box=await p.locator('canvas').boundingBox();
      await p.mouse.move(box.x+box.width/2,box.y+box.height/2);
      await p.mouse.down();await p.mouse.move(box.x+box.width*.75,box.y+box.height/2,{steps:3});await p.mouse.up();
      ok(Math.abs((await p.evaluate(()=>turn))-.25)<.008);
      await p.locator('#toggle').click();await p.waitForFunction(()=>turn>.27);
      await p.locator('#toggle').click();
      const info=await p.evaluate(()=>{
        const n=tips.find(t=>t.i===ids.get('DDM.Schur.condensation'));
        const r=canvas.getBoundingClientRect(),[x,y]=scene.project(n.point);
        return [r.left+x*r.width/1080,r.top+y*r.height/(mobile.matches?1980:864)]
      });
      await p.mouse.click(...info);
      ok(await p.locator('dialog').isVisible());ok.equal(errors.length,0);
      const tested=await p.evaluate(()=>records.every(j=>D.snippets[j]&&D.decl[j][2]>0));
      ok(tested);
      console.log(width,'passed rotation, 31 moving captions and their hit areas, search, filter, drag, tip and all 6263 excerpts.');
      await p.close();
    }
  }finally{await b.close()}
})().catch(e=>{console.error(e);process.exitCode=1})
