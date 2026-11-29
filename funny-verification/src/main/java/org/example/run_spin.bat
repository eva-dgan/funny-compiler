@echo off
setlocal
set DEF=
set OUT=logs
if /I "%1"=="FIXED" (
  set DEF=-DFIXED
  set OUT=logs_fixed
)
if exist %OUT% rmdir /S /Q %OUT%
mkdir %OUT%
for %%P in (s1_no_error s2_ack_after_req s3_ack_then_idle s4_idle_then_req l1_response l2_response_fair w1_ef_ack w2_ef_error) do call :check %%P
echo.
echo Done. Logs and traces: %OUT%
endlocal
exit /b 0

:check
findstr /V /B /C:"ltl " reqresp.pml > %OUT%\%1.pml
findstr /B /C:"ltl %1 " reqresp.pml >> %OUT%\%1.pml
pushd %OUT%
spin %DEF% -a %1.pml > nul 2>&1
gcc -O2 -o pan_%1.exe pan.c > nul 2>&1
pan_%1.exe -a > %1.log 2>&1
findstr /C:"errors: 0" %1.log > nul
if errorlevel 1 (echo %1  VIOLATED) else (echo %1  HOLDS)
if exist %1.pml.trail spin %DEF% -t -p %1.pml > %1.trace.txt 2>&1
del /Q pan.* pan_%1.exe _spin_nvr.tmp > nul 2>&1
popd
exit /b 0
