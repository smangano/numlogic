"""Run a repo script with the repo directory appended (not prepended) to sys.path,
so sibling-module imports work but nothing can shadow the standard library."""
import runpy, sys
repo, script = sys.argv[1], sys.argv[2]
sys.path.append(repo)
sys.argv = [script]
runpy.run_path(repo + "/" + script, run_name="__main__")
